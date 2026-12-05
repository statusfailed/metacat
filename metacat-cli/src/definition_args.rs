//! Keep each repeated `--allow-defs` occurrence as a judgment/formation pair.

use clap::{Arg, ArgAction, ArgMatches, Args, Command, FromArgMatches};
use hexpr::Hexpr;
use metacat::theory::DefinitionAuthorization;

#[derive(Debug)]
pub struct DefinitionArgs {
    pub authorizations: Vec<DefinitionAuthorization>,
}

impl DefinitionArgs {
    pub fn as_option(&self) -> Option<&[DefinitionAuthorization]> {
        (!self.authorizations.is_empty()).then_some(self.authorizations.as_slice())
    }
}

impl Args for DefinitionArgs {
    fn augment_args(command: Command) -> Command {
        command.arg(
            Arg::new("allow_defs")
                .long("allow-defs")
                .value_names(["JUDGMENT", "FORMATION"])
                .num_args(1..=2)
                .action(ArgAction::Append)
                .value_parser(parse_hexpr)
                .help("Authorize definitions with a 2 -> 1 judgment and optional 1 -> 1 formation hexpr. Repeat for multiple pairs; use -- before files when omitting formation."),
        )
    }

    fn augment_args_for_update(command: Command) -> Command {
        Self::augment_args(command)
    }
}

impl FromArgMatches for DefinitionArgs {
    fn from_arg_matches(matches: &ArgMatches) -> Result<Self, clap::Error> {
        let authorizations = matches
            .get_occurrences::<Hexpr>("allow_defs")
            .into_iter()
            .flatten()
            .map(|mut occurrence| DefinitionAuthorization {
                judgment: occurrence.next().expect("required judgment").clone(),
                formation: occurrence.next().cloned(),
            })
            .collect();
        Ok(Self { authorizations })
    }

    fn update_from_arg_matches(&mut self, matches: &ArgMatches) -> Result<(), clap::Error> {
        if matches.contains_id("allow_defs") {
            *self = Self::from_arg_matches(matches)?;
        }
        Ok(())
    }
}

fn parse_hexpr(text: &str) -> Result<Hexpr, String> {
    let mut expressions = hexpr::parse_hexprs(text).map_err(|e| e.to_string())?;
    if expressions.len() != 1 {
        return Err("expected one hexpr per argument".into());
    }
    Ok(expressions.remove(0))
}
