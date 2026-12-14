//! Descriptions on the file system.

use alloc::string::String;
use std::path::{Component, Path, PathBuf};

use crate::import::Files;

/// The descriptions in a directory of the file system, and in the directories under it.
///
/// Paths are relative to the directory. A path that leaves it is not read: an absolute
/// path, one that starts with `..`, and one that a symbolic link takes outside it. A
/// description from an untrusted source names files to read (`lean/Spec/Did.md`, Section
/// 8), and this keeps them to the directory given.
///
/// The check is of the path, and the file is opened after it: what it guards against is
/// the paths a description names, not a change to the file system in between. A root
/// that someone else can write to, who could swap a symbolic link in at that moment, is
/// not confined by it.
///
/// To read a description that imports from its parent directory, as `../shared/a.did`
/// does, give the parent, and the description's path in it.
#[derive(Clone, Debug)]
pub struct Directory {
    root: PathBuf,
}

impl Directory {
    /// The descriptions in `root`.
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Directory { root: root.into() }
    }
}

impl Files for Directory {
    fn read(&self, path: &str) -> Option<String> {
        let relative = Path::new(path);
        if !relative
            .components()
            .all(|c| matches!(c, Component::Normal(_)))
        {
            return None;
        }
        let root = self.root.canonicalize().ok()?;
        let file = root.join(relative).canonicalize().ok()?;
        if !file.starts_with(&root) {
            return None;
        }
        std::fs::read_to_string(file).ok()
    }
}
