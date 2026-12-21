//! Embeds the sensor CSVs replayed by the Autoware DAG.
//!
//! `IMU_CSV_PATH` and `VELOCITY_CSV_PATH` name the files. Each becomes a `&str` constant in
//! `$OUT_DIR/csv_data.rs`; an unset or unreadable path gives an empty constant, and the DAG
//! then falls back to synthetic inputs.

use std::{env, fs, path::PathBuf};

/// (environment variable, generated constant)
const CSV_INPUTS: [(&str, &str); 2] = [
    ("IMU_CSV_PATH", "IMU_CSV_DATA_STR"),
    ("VELOCITY_CSV_PATH", "VELOCITY_CSV_DATA_STR"),
];

fn main() {
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR is not set"));

    println!("cargo:rerun-if-changed=build.rs");
    let mut generated = String::new();
    for (var, constant) in CSV_INPUTS {
        // Rebuild when the variable or the file it points to changes.
        println!("cargo:rerun-if-env-changed={var}");
        let path = env::var(var).ok().filter(|path| !path.is_empty());
        let contents = match &path {
            Some(path) => {
                println!("cargo:rerun-if-changed={path}");
                fs::read_to_string(path).unwrap_or_else(|err| {
                    println!("cargo:warning=failed to read {var} from {path}: {err}");
                    String::new()
                })
            }
            None => String::new(),
        };
        generated.push_str(&format!("pub const {constant}: &str = {contents:?};\n"));
    }

    fs::write(out_dir.join("csv_data.rs"), generated)
        .expect("failed to write generated csv constants");
}
