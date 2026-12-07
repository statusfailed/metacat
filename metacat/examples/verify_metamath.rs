//! Machine-readable validation for translate_metamath.py's generated theories.
//!
//! Each declaration is checked independently here. The translator subsequently
//! removes failures and their dependent declarations; a failed theorem is never
//! promoted to an axiom. No custom Cargo example registration is needed.

use metacat::dv::dv_check;
use metacat::theory::{DefinitionAuthorization, Theory, TheoryId, TheorySet};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::Instant;

#[path = "verify_metamath/stream.rs"]
mod stream;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let mut paths = Vec::new();
    let mut authorizations = Vec::new();
    let mut streaming = false;
    while let Some(arg) = args.next() {
        if arg == "--stream-generated" {
            streaming = true;
        } else if arg == "--allow-defs" {
            authorizations.push(DefinitionAuthorization {
                judgment: args.next().ok_or("expected a judgment hexpr")?.parse()?,
                formation: Some(args.next().ok_or("expected a formation hexpr")?.parse()?),
            });
        } else {
            paths.push(arg.into());
        }
    }
    if paths.is_empty() {
        return Err("expected one or more Hex files".into());
    }
    let allow_defs = (!authorizations.is_empty()).then_some(authorizations.as_slice());
    let start = Instant::now();
    eprintln!("Loading {paths:?}");
    let (theories, bodies) = if streaming {
        stream::load(&paths, allow_defs)?
    } else {
        (
            TheorySet::from_files_with_definitions(paths, allow_defs)?,
            BTreeMap::new(),
        )
    };
    let theory = &theories.theories[&TheoryId("set.proof".parse()?)];
    let Theory::Theory { arrows, .. } = theory else {
        return Err("expected set.proof".into());
    };
    eprintln!(
        "Loaded {} declarations in {:.1}s",
        arrows.len(),
        start.elapsed().as_secs_f64()
    );
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut failures = 0;
    let declarations: Vec<_> = arrows.iter().collect();
    let next = AtomicUsize::new(0);
    // Each check owns its temporary graphs and reads the same immutable theory.
    // Bound concurrency to keep large proofs' temporary memory under control.
    let workers = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1)
        .min(4);
    eprintln!("Checking with {workers} workers");
    let (sender, receiver) = mpsc::sync_channel(workers * 2);
    std::thread::scope(|scope| -> Result<(), Box<dyn std::error::Error>> {
        for _ in 0..workers {
            let sender = sender.clone();
            let declarations = &declarations;
            let next = &next;
            let bodies = &bodies;
            scope.spawn(move || {
                let mut files = BTreeMap::new();
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some((name, arrow)) = declarations.get(index) else {
                        break;
                    };
                    let result = (|| -> Result<_, Box<dyn std::error::Error>> {
                        let body = bodies.get(*name);
                        let mut proof = match (body, &arrow.definition) {
                            (Some(body), _) => hexpr::try_interpret(
                                &theory.local_signature(), &body.parse(&mut files)?
                            )?.map_nodes(|_| ()),
                            (None, Some(proof)) => proof.clone(),
                            (None, None) => hexpr::try_interpret(
                                &theory.local_signature(),
                                &name.as_str().parse()?,
                            )?
                            .map_nodes(|_| ()),
                        };
                        if let Some(body) = body {
                            // All derived rules must have bodies, and generated
                            // dependencies must precede their callers. Thus a
                            // successful complete run proves every used rule;
                            // header loading never trusts a circular derivation.
                            for dependency in &proof.hypergraph.edges {
                                if bodies.get(dependency).is_some_and(|d| d.order >= body.order) {
                                    return Ok((true, format!(
                                        "FAIL\t{name}\tforward or cyclic proof dependency {dependency}"
                                    )));
                                }
                            }
                        }
                        Ok(
                            match dv_check(
                                theory,
                                arrow.type_maps.0.clone(),
                                arrow.type_maps.1.clone(),
                                arrow.ar.as_ref(),
                                &mut proof,
                                allow_defs,
                            ) {
                                Ok(result) => {
                                    (false, format!("OK\t{name}\t{}", result.saturation.target))
                                }
                                Err(error) => (
                                    true,
                                    format!(
                                        "FAIL\t{name}\t{}",
                                        error.to_string().replace(['\n', '\t'], " ")
                                    ),
                                ),
                            },
                        )
                    })()
                    .map_err(|error| error.to_string());
                    if sender.send(result).is_err() {
                        break;
                    }
                }
            });
        }
        drop(sender);
        let result = (|| -> Result<(), Box<dyn std::error::Error>> {
            for (index, result) in receiver.iter().enumerate() {
                let (failed, line) = result.map_err(io::Error::other)?;
                failures += usize::from(failed);
                writeln!(output, "{line}")?;
                output.flush()?;
                if (index + 1) % 1000 == 0 {
                    eprintln!(
                        "Checked {} / {}, {} failures, {:.1}s",
                        index + 1,
                        arrows.len(),
                        failures,
                        start.elapsed().as_secs_f64()
                    );
                }
            }
            Ok(())
        })();
        // Wake blocked senders if interpreting a declaration or writing fails.
        drop(receiver);
        result
    })?;
    eprintln!(
        "Checked all {} declarations: {failures} failures, {:.1}s",
        arrows.len(),
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
