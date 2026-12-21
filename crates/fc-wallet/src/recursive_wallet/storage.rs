use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use serde::{de::DeserializeOwned, Serialize};

pub(super) const LIMIT: usize = 3 * 1024 * 1024;

pub(super) fn read(path: &Path) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    File::open(path)
        .map_err(|e| e.to_string())?
        .take((LIMIT + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > LIMIT {
        return Err("record exceeds wallet bound".into());
    }
    Ok(bytes)
}

pub(super) fn unpack<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    let (value, tail) = postcard::take_from_bytes(bytes).map_err(|e| e.to_string())?;
    if !tail.is_empty() {
        return Err("trailing wallet record data".into());
    }
    Ok(value)
}

pub(super) fn pack<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    postcard::to_allocvec(value).map_err(|e| e.to_string())
}

pub(super) fn load<T: DeserializeOwned>(path: &Path) -> Result<T, String> {
    unpack(&read(path)?)
}

pub(super) fn nonce<const N: usize>() -> Result<[u8; N], String> {
    let mut bytes = [0u8; N];
    getrandom::getrandom(&mut bytes).map_err(|e| e.to_string())?;
    Ok(bytes)
}

pub(super) fn exists(path: &Path) -> Result<bool, String> {
    path.try_exists().map_err(|e| e.to_string())
}

pub(super) fn locked(dir: &Path) -> Result<File, String> {
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .open(dir.join(".lock"))
        .map_err(|e| e.to_string())?;
    file.lock().map_err(|e| e.to_string())?;
    Ok(file)
}

pub(super) fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if bytes.len() > LIMIT {
        return Err("record exceeds wallet bound".into());
    }
    let parent = path.parent().ok_or("record needs a parent directory")?;
    let temp = parent.join(format!(
        ".pending-{}",
        fc_boundary::encode_hex(&nonce::<16>()?)
    ));
    let result = (|| -> std::io::Result<()> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&temp)?;
        file.write_all(bytes)?;
        file.sync_all()?;
        fs::rename(&temp, path)?;
        File::open(parent)?.sync_all()
    })();
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result.map_err(|e| e.to_string())
}

/// The recovery directory is authoritative. Hold its lock across a wallet
/// operation, including any external side effect. A stale local copy never wins.
pub(super) struct Mirrored<'a> {
    _guards: [File; 2],
    local: &'a Path,
    recovery: &'a Path,
}

impl<'a> Mirrored<'a> {
    pub(super) fn new(local: &'a Path, recovery: &'a Path) -> Result<Self, String> {
        let l = local.canonicalize().map_err(|e| e.to_string())?;
        let r = recovery.canonicalize().map_err(|e| e.to_string())?;
        if l == r {
            return Err("separate recovery directory required".into());
        }
        let (first, second) = if l < r {
            (local, recovery)
        } else {
            (recovery, local)
        };
        Ok(Self {
            _guards: [locked(first)?, locked(second)?],
            local,
            recovery,
        })
    }

    pub(super) fn initialize(&self) -> Result<(), String> {
        if exists(&self.recovery.join("native.fcj"))? || exists(&self.local.join("native.fcj"))? {
            return Err("native journal already exists".into());
        }
        Ok(())
    }

    pub(super) fn load(&self) -> Result<Vec<u8>, String> {
        // A previous rename may have succeeded despite a failed directory
        // sync. Establish durability again before permitting a retry.
        File::open(self.recovery)
            .and_then(|dir| dir.sync_all())
            .map_err(|e| e.to_string())?;
        read(&self.recovery.join("native.fcj"))
    }

    pub(super) fn local(&self) -> Result<Option<Vec<u8>>, String> {
        let path = self.local.join("native.fcj");
        if exists(&path)? {
            Ok(Some(read(&path)?))
        } else {
            Ok(None)
        }
    }

    pub(super) fn sync_local(&self, bytes: &[u8]) -> Result<(), String> {
        let path = self.local.join("native.fcj");
        write(&path, bytes)
    }

    pub(super) fn commit(&self, bytes: &[u8]) -> Result<(), String> {
        #[cfg(test)]
        interrupt(1)?;
        write(&self.recovery.join("native.fcj"), bytes)?;
        #[cfg(test)]
        interrupt(2)?;
        self.sync_local(bytes)?;
        #[cfg(test)]
        interrupt(3)?;
        Ok(())
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static INTERRUPT: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}
#[cfg(test)]
fn interrupt(at: u8) -> Result<(), String> {
    if INTERRUPT.get() == at {
        INTERRUPT.set(0);
        return Err("interrupted durable write".into());
    }
    Ok(())
}
