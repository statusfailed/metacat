use std::path::Path;
use std::process::Command;

fn example() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/syntactic-definitions.hex")
}

#[test]
fn checks_the_example_with_authorization_and_rejects_missing_or_invalid_authorization() {
    let good = Command::new(env!("CARGO_BIN_EXE_metacat"))
        .args([
            "check",
            "--theory",
            "proof",
            "--allow-defs",
            "(iff |-)",
            "--",
        ])
        .arg(example())
        .output()
        .unwrap();
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    let output = String::from_utf8_lossy(&good.stdout);
    assert!(output.contains("proof dfand"));
    assert!(output.contains("proof dfnonempty"));
    assert!(output.contains("proof nonempty-just"));

    let missing = Command::new(env!("CARGO_BIN_EXE_metacat"))
        .arg("check")
        .arg(example())
        .output()
        .unwrap();
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("--allow-defs"));

    let invalid = Command::new(env!("CARGO_BIN_EXE_metacat"))
        .args(["check", "--allow-defs", "not", "--"])
        .arg(example())
        .output()
        .unwrap();
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("2 -> 1"));
}

#[test]
fn cli_checks_generated_freshness_conditions() {
    let directory =
        std::env::temp_dir().join(format!("metacat-definition-test-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("bad.hex");
    let text = include_str!("../../examples/syntactic-definitions.hex");
    std::fs::write(
        &path,
        format!(
            r#"{text}
      (!definition proof (bad : 1 -> 1) ([x A . A] bad) ([x A] in))
      (def proof exploit (dv (del sel)) : [x A .]
        -> ([x A . A x A] {{bad in}} iff |-)
        = (biid df-bad))
    "#
        ),
    )
    .unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_metacat"))
        .args(["check", "--allow-defs", "(iff |-)", "--"])
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(&path).unwrap();
    std::fs::remove_dir(&directory).unwrap();
    assert!(!result.status.success());
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(error.contains("proof exploit"), "{error}");
    assert!(error.contains("forbidden reachability"), "{error}");
}

#[test]
fn checks_formula_and_class_definitions_with_their_formation_wrappers() {
    for example in [
        "syntactic-definitions-formation.hex",
        "syntactic-definitions-sorted.hex",
    ] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../examples")
            .join(example);
        let args = [
            "--allow-defs",
            "(iff |-)",
            "wff",
            "--allow-defs",
            "(= |-)",
            "class",
        ];
        let result = Command::new(env!("CARGO_BIN_EXE_metacat"))
            .arg("check")
            .args(args)
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let output = String::from_utf8_lossy(&result.stdout);
        for name in ["wa", "wnonempty", "csingleton"] {
            assert!(output.contains(&format!("proof {name} :")), "{output}");
        }
        let invalid = Command::new(env!("CARGO_BIN_EXE_metacat"))
            .args([
                "check",
                "--allow-defs",
                "(iff |-)",
                "iff",
                "--allow-defs",
                "(= |-)",
                "class",
            ])
            .arg(&path)
            .output()
            .unwrap();
        assert!(!invalid.status.success());
        assert!(
            String::from_utf8_lossy(&invalid.stderr).contains("formation must have shape 1 -> 1")
        );
    }
}

#[test]
fn cli_enforces_freshness_in_formation_rules() {
    let path =
        std::env::temp_dir().join(format!("metacat-formation-dv-{}.hex", std::process::id()));
    let text = include_str!("../../examples/syntactic-definitions-formation.hex")
        .replace("(def wnonempty (dv (del sel))", "(def wnonempty");
    std::fs::write(&path, text).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_metacat"))
        .args([
            "check",
            "--allow-defs",
            "(iff |-)",
            "wff",
            "--allow-defs",
            "(= |-)",
            "class",
        ])
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("proof wnonempty"));
}
