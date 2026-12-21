#![cfg(feature = "pcd-fri")]

use std::{fs, path::PathBuf, process::Command};

struct TempRun(PathBuf);

impl Drop for TempRun {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn encrypted_fixture_roundtrip_across_processes_recovers_pending_delivery() {
    let mut random = [0u8; 16];
    getrandom::getrandom(&mut random).unwrap();
    let temp = TempRun(std::env::temp_dir().join(format!(
        "fc-pcd-recovery-{}",
        fc_boundary::encode_hex(&random)
    )));
    let driver = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../scripts/pcd_relay.py");
    let run = Command::new("python3")
        .arg(driver)
        .args(["--worker", env!("CARGO_BIN_EXE_fc-pcd-wallet")])
        .arg("--output")
        .arg(&temp.0)
        .args(["--layers", "2", "--recovery"])
        .env("RAYON_NUM_THREADS", "4")
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(temp.0.join("fixture/w002/backup").is_file());
    assert_eq!(
        fs::metadata(temp.0.join("failures.jsonl")).unwrap().len(),
        0
    );
}
