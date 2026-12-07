//! Index the translator's generated proof bodies without keeping them in RAM.
//! Only proof-category definitions are removed from the loader input. Their
//! original bytes are checked later; syntax definitions and macro elaboration
//! still go through the normal loader, including its dependency validation.

use hexpr::{Hexpr, Operation};
use metacat::theory::{DefinitionAuthorization, RawTheorySet, Theory, TheoryId, TheorySet};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};

type Error = Box<dyn std::error::Error>;

pub struct Body {
    path: PathBuf,
    offset: u64,
    length: u64,
    pub order: usize,
}

impl Body {
    /// Each worker owns its file handles; seeking never races another worker.
    pub fn parse(&self, files: &mut BTreeMap<PathBuf, File>) -> Result<Hexpr, Error> {
        if !files.contains_key(&self.path) {
            files.insert(self.path.clone(), File::open(&self.path)?);
        }
        let file = files.get_mut(&self.path).unwrap();
        file.seek(SeekFrom::Start(self.offset))?;
        let mut text = String::new();
        file.take(self.length).read_to_string(&mut text)?;
        if text.len() as u64 != self.length {
            return Err("generated proof file was truncated during verification".into());
        }
        Ok(text.parse()?)
    }
}

pub fn load(
    paths: &[PathBuf],
    allow_defs: Option<&[DefinitionAuthorization]>,
) -> Result<(TheorySet, BTreeMap<Operation, Body>), Error> {
    let mut bodies = BTreeMap::new();
    let mut raw: Option<RawTheorySet> = None;
    for path in paths {
        let header = index(path, &mut bodies)?;
        let next = RawTheorySet::from_text(&header)?;
        raw = Some(match raw {
            Some(previous) => previous.merge(next)?,
            None => next,
        });
    }
    let theories = TheorySet::from_raw_with_definitions(raw.ok_or("no input files")?, allow_defs)?;
    let Theory::Theory { arrows, .. } = &theories.theories[&TheoryId("set.proof".parse()?)] else {
        return Err("expected set.proof".into());
    };
    // An unrecognized definition layout must never silently become an axiom.
    if arrows.values().any(|arrow| arrow.definition.is_some()) {
        return Err("--stream-generated requires the translator's definition layout".into());
    }
    if bodies.keys().any(|name| !arrows.contains_key(name)) {
        return Err("indexed proof has no declaration in set.proof".into());
    }
    Ok((theories, bodies))
}

/// Recognize the deliberately fixed layout emitted by declaration/proof_hex.
/// The body is still parsed as a full Hexpr when checked, so this indexer is
/// not an alternative proof parser. Unexpected layouts fail explicitly.
fn index(path: &Path, bodies: &mut BTreeMap<Operation, Body>) -> Result<String, Error> {
    let mut input = BufReader::new(File::open(path)?);
    let mut header = String::new();
    let mut line = String::new();
    let mut position = 0_u64;
    let mut in_proof = false;
    loop {
        line.clear();
        let count = input.read_line(&mut line)?;
        if count == 0 {
            break;
        }
        position += count as u64;
        if line.starts_with("(theory ") {
            in_proof = line.split_whitespace().nth(1) == Some("set.proof");
        } else if line.trim() == "})" {
            in_proof = false;
        }
        if !in_proof || !line.starts_with("  (def ") {
            header.push_str(&line);
            continue;
        }
        let name: Operation = line
            .split_whitespace()
            .nth(1)
            .ok_or("missing definition name")?
            .parse()?;
        if bodies.contains_key(&name) {
            return Err(format!("duplicate streamed definition {name}").into());
        }
        header.push_str(&line.replacen("(def ", "(arr ", 1));
        let offset = loop {
            line.clear();
            if input.read_line(&mut line)? == 0 {
                return Err(format!("{name}: missing generated proof body").into());
            }
            let start = position;
            position += line.len() as u64;
            if line.starts_with("    = {") {
                break start + "    = ".len() as u64;
            }
            if !line.starts_with("    : ") && !line.starts_with("    -> ") {
                return Err(format!("{name}: unexpected generated declaration layout").into());
            }
            header.push_str(&line);
        };
        header.push_str(")\n");
        let mut depth = 0_usize;
        let mut start = offset - "    = ".len() as u64;
        let mut from = "    = ".len();
        let end = loop {
            if let Some(end) = body_end(&line, from, &mut depth)? {
                break start + end as u64;
            }
            line.clear();
            if input.read_line(&mut line)? == 0 {
                return Err(format!("{name}: truncated generated proof body").into());
            }
            start = position;
            position += line.len() as u64;
            from = 0;
        };
        let order = bodies.len();
        bodies.insert(
            name,
            Body {
                path: path.to_owned(),
                offset,
                length: end - offset,
                order,
            },
        );
    }
    Ok(header)
}

/// Locate the closing brace of a generated body, including one-line bodies.
/// Hexpr parsing later validates delimiter kinds and all remaining syntax.
fn body_end(line: &str, from: usize, depth: &mut usize) -> Result<Option<usize>, Error> {
    for (index, byte) in line.bytes().enumerate().skip(from) {
        match byte {
            b'#' => break,
            b'(' | b'[' | b'{' => *depth += 1,
            b')' | b']' | b'}' => {
                *depth = depth.checked_sub(1).ok_or("unbalanced proof body")?;
                if *depth == 0 {
                    if line[index + 1..].split('#').next().unwrap().trim() != ")" {
                        return Err("unexpected text after generated proof body".into());
                    }
                    return Ok(Some(index + 1));
                }
            }
            _ => {}
        }
    }
    Ok(None)
}
