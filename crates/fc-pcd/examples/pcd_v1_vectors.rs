use std::path::PathBuf;

use fc_pcd::pcd::fixtures::{
    build, render_blocks, render_claims, render_envelope, render_projection,
};

fn main() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let output = args
        .next()
        .map(PathBuf::from)
        .ok_or("expected an output directory")?;
    if args.next().is_some() {
        return Err("expected exactly one output directory".into());
    }
    std::fs::create_dir_all(&output).map_err(|e| e.to_string())?;
    for (label, reverse) in [("forward", false), ("reverse", true)] {
        let fixture = build(reverse).map_err(|e| format!("{label}: {e:?}"))?;
        if !reverse {
            std::fs::write(output.join("continuation.hex"), render_envelope(&fixture))
                .map_err(|e| e.to_string())?;
        }
        for (suffix, data) in [
            ("blocks", render_blocks(&fixture)),
            ("projection", render_projection(&fixture)),
            ("claims", render_claims(&fixture)),
        ] {
            std::fs::write(output.join(format!("{label}.{suffix}")), data)
                .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}
