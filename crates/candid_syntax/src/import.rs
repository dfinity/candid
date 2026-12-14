//! Imports (`lean/Spec/Did.md`, Section 5.3): a description and those it imports,
//! expanded into one description without imports, which [`interface::check`] then gives
//! its meaning. A transcription of `lean/Candid/Did/Import.lean`, and of
//! `checkDescriptionIn` in `lean/Candid/Did/Check.lean`.
//!
//! **Reachability** is the one place this is not written as the model is: which
//! descriptions each reaches is a row of bits ([`Reachable`]), built once, where the model
//! walks the graph for each question. The answers are the same sets.
//!
//! **Paths** name descriptions, segments separated by `/`. An import's path is resolved
//! against the directory of the description that contains it, and normalized textually
//! ([`normalize`]), so equal files have equal paths. [`Files`] is asked for each path in
//! that form.
//!
//! **Loading** is a depth-first walk from the description being read, in the model's
//! order: a description already on the chain of imports that led to it is a cycle, one
//! already loaded along another chain is not read again, and each is recorded after those
//! it imports. The walk keeps its chain in a vector, not on the call stack, and
//! [`Limits::descriptions`] bounds how many it reads.
//!
//! **Methods** are counted by the description they come from: the set of descriptions
//! whose own service declarations contribute, reached through `import service` alone. A
//! description two chains reach is in the set once, so a diamond of `import service`
//! merges its methods once, and a plain `import` never adds to the set.
//!
//! **Spans.** Each description's text takes its own range of offsets
//! ([`lex`](crate::lex::lex)'s `base`), so a span in the expansion, which mixes the
//! definitions of several descriptions, says which one it is in; [`Sources::locate`] takes
//! an error back to that description.

use alloc::borrow::ToOwned;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use crate::Limits;
use crate::description::{Definition, Description, ServiceDeclaration};
use crate::error::{ReadError, Rejection, Span};
use crate::interface::{self, Interface};
use crate::lex;
use crate::parser::{Parser, TypeExpression, TypeKind};

/// Where [`read_description_file`](crate::read_description_file) reads descriptions from:
/// the one being read, and those it imports.
///
/// A path is in normal form ([`normalize`]): segments separated by `/`, with no `.` or
/// empty segment, and `..` only at the start of a relative path. A relative path is
/// relative to wherever the implementation reads from; an absolute path starts with `/`,
/// and how it resolves is up to the implementation (`lean/Spec/Did.md`, Section 5.3).
///
/// Implemented for a closure, and for a map from paths to texts.
pub trait Files {
    /// The text of the description at `path`, or `None` if it cannot be read.
    fn read(&self, path: &str) -> Option<String>;
}

impl<F: Fn(&str) -> Option<String>> Files for F {
    fn read(&self, path: &str) -> Option<String> {
        self(path)
    }
}

/// Each path, in normal form, and its text.
impl Files for BTreeMap<String, String> {
    fn read(&self, path: &str) -> Option<String> {
        self.get(path).cloned()
    }
}

/// A path in normal form (`lean/Spec/Did.md`, Section 5.3): `.` and empty segments
/// removed, and each `..` removing the segment before it, unless that is `..` too. With
/// nothing before it, `..` stays in a relative path, naming the parent directory, and is
/// dropped from an absolute one.
pub fn normalize(path: &str) -> String {
    let absolute = path.starts_with('/');
    let mut segments: Vec<&str> = Vec::new();
    for segment in path.split('/') {
        match segment {
            "" | "." => {}
            ".." => match segments.last() {
                Some(&"..") => segments.push(".."),
                Some(_) => {
                    segments.pop();
                }
                None if absolute => {}
                None => segments.push(".."),
            },
            s => segments.push(s),
        }
    }
    let body = segments.join("/");
    if absolute {
        ["/", &body].concat()
    } else {
        body
    }
}

/// The path an import of `path` names, in the description at the normalized path `base`.
fn resolve(base: &str, path: &str, span: Span) -> Result<String, ReadError> {
    if path.is_empty() {
        return Err(ReadError::new(span, Rejection::EmptyPath));
    }
    if path.starts_with('/') {
        return Ok(normalize(path));
    }
    let directory = match base.rfind('/') {
        Some(i) => &base[..=i],
        None => "",
    };
    Ok(normalize(&[directory, path].concat()))
}

/// The texts read, each with the range of offsets its spans take.
pub(crate) struct Sources {
    /// Each description's path and the offset its text starts at, in the order read.
    texts: Vec<(String, usize)>,
    /// The offset the next text starts at: one past the end of the last, so that the end
    /// of one text, where "end of input" is, is not the start of the next.
    next: usize,
    /// The path of the description being read, which an error is in until its text is
    /// read: `None` for text given to `read_description`, which has no path.
    root: Option<String>,
}

impl Sources {
    pub(crate) fn new(root: Option<&str>) -> Self {
        Sources {
            texts: Vec::new(),
            next: 0,
            root: root.map(normalize),
        }
    }

    /// Record a text of `length` bytes, and return the offset its spans start at, or
    /// `None` if its offsets would not fit a `usize`: on a 32-bit target, texts of 4 GiB
    /// together, which a long chain of imports can reach without holding them all.
    fn add(&mut self, path: &str, length: usize) -> Option<usize> {
        let base = self.next;
        self.next = base.checked_add(length)?.checked_add(1)?;
        self.texts.push((path.to_owned(), base));
        Some(base)
    }

    /// The error, in the description its span is in.
    pub(crate) fn locate(&self, e: ReadError) -> ReadError {
        let start = e.span().start;
        let i = self.texts.partition_point(|(_, base)| *base <= start);
        match i.checked_sub(1) {
            Some(i) => {
                let (path, base) = &self.texts[i];
                let path = if i == 0 {
                    self.root.clone()
                } else {
                    Some(path.clone())
                };
                e.located(path, *base)
            }
            None => e.located(self.root.clone(), 0),
        }
    }
}

/// A description as loaded: its path, its parse, and its imports, resolved, each with
/// whether it is `import service` and the span of its path.
struct Loaded {
    location: String,
    description: Description,
    imports: Vec<(bool, String, Span)>,
}

/// The description at `root` and every description it imports, directly or indirectly,
/// each after those it imports.
fn load_all(
    files: &dyn Files,
    root: &str,
    limits: &Limits,
    sources: &mut Sources,
) -> Result<Vec<Loaded>, ReadError> {
    let mut done: Vec<Loaded> = Vec::new();
    let mut loaded: BTreeSet<String> = BTreeSet::new();
    // The chain of imports from the description being read to the one being loaded:
    // each description on it, and how many of its imports have been followed.
    let mut chain: Vec<(Loaded, usize)> = Vec::new();
    let mut on_chain: BTreeSet<String> = BTreeSet::new();
    let mut next = Some((root.to_owned(), None::<Span>));
    loop {
        if let Some((location, span)) = next.take() {
            let at = span.unwrap_or_default();
            if on_chain.contains(&location) {
                return Err(ReadError::new(at, Rejection::ImportCycle(location)));
            }
            if !loaded.contains(&location) {
                // Before the read: the limit bounds what is read, not only what is parsed.
                if sources.texts.len() >= limits.descriptions {
                    return Err(ReadError::new(at, Rejection::TooManyDescriptions));
                }
                let Some(text) = files.read(&location) else {
                    return Err(ReadError::new(at, Rejection::CannotImport(location)));
                };
                let Some(base) = sources.add(&location, text.len()) else {
                    return Err(ReadError::new(at, Rejection::TooMuchText));
                };
                let tokens = lex::lex(&text, base)?;
                let description = Parser::new(tokens, base + text.len(), *limits).description()?;
                let imports = description
                    .imports
                    .iter()
                    .map(|i| Ok((i.service, resolve(&location, &i.path, i.span)?, i.span)))
                    .collect::<Result<Vec<_>, ReadError>>()?;
                on_chain.insert(location.clone());
                chain.push((
                    Loaded {
                        location,
                        description,
                        imports,
                    },
                    0,
                ));
            }
        }
        let Some((top, followed)) = chain.last_mut() else {
            return Ok(done);
        };
        if let Some((_, location, span)) = top.imports.get(*followed) {
            next = Some((location.clone(), Some(*span)));
            *followed += 1;
        } else {
            let (l, _) = chain.pop().expect("the chain has a top");
            on_chain.remove(&l.location);
            loaded.insert(l.location.clone());
            done.push(l);
        }
    }
}

/// Which descriptions each reaches by imports for which an edge test holds, itself
/// included: a row of bits for each. `all` has each description after those it imports,
/// so a row is its own bit and the union of its imports' rows, built in one pass. Asking
/// whether one description reaches another is then one lookup, where walking the graph
/// for each is quadratic in a chain of imports, and worse in a dense graph.
struct Reachable {
    words: usize,
    bits: Vec<u64>,
}

impl Reachable {
    fn new(all: &[Loaded], index: &BTreeMap<&str, usize>, edge: fn(bool) -> bool) -> Self {
        let words = all.len().div_ceil(64);
        let mut bits = alloc::vec![0u64; all.len() * words];
        for (i, l) in all.iter().enumerate() {
            bits[i * words + i / 64] |= 1 << (i % 64);
            for (service, location, _) in &l.imports {
                if !edge(*service) {
                    continue;
                }
                let m = index[location.as_str()];
                debug_assert!(m < i, "each description comes after those it imports");
                let (before, row) = bits.split_at_mut(i * words);
                for (w, word) in row[..words].iter_mut().enumerate() {
                    *word |= before[m * words + w];
                }
            }
        }
        Reachable { words, bits }
    }

    fn reaches(&self, from: usize, to: usize) -> bool {
        self.bits[from * self.words + to / 64] & (1 << (to % 64)) != 0
    }

    /// Every description `from` reaches, in the order of `all`: set bits only, each found
    /// in one step.
    fn reached(&self, from: usize) -> impl Iterator<Item = usize> + '_ {
        let row = &self.bits[from * self.words..(from + 1) * self.words];
        row.iter().enumerate().flat_map(|(w, &word)| {
            let mut rest = word;
            core::iter::from_fn(move || {
                (rest != 0).then(|| {
                    let b = rest.trailing_zeros() as usize;
                    rest &= rest - 1;
                    w * 64 + b
                })
            })
        })
    }
}

/// Every type name a type expression uses, in order, with where it is used.
fn type_names<'a>(t: &'a TypeExpression, names: &mut Vec<(&'a str, Span)>) {
    match &t.kind {
        TypeKind::Primitive(_) => {}
        TypeKind::Name(name) => names.push((name, t.span)),
        TypeKind::Opt(t) | TypeKind::Vec(t) => type_names(t, names),
        TypeKind::Record(fields) | TypeKind::Variant(fields) => {
            fields.iter().for_each(|(_, t)| type_names(t, names));
        }
        TypeKind::Func {
            parameters,
            results,
            ..
        } => parameters
            .iter()
            .chain(results)
            .for_each(|t| type_names(t, names)),
        TypeKind::Service(methods) => methods.iter().for_each(|(_, t)| type_names(t, names)),
    }
}

/// Every type name a description uses, in its definitions and its service declaration.
fn description_names(d: &Description) -> Vec<(&str, Span)> {
    let mut names = Vec::new();
    for definition in &d.definitions {
        type_names(&definition.type_expression, &mut names);
    }
    if let Some(s) = &d.service {
        for t in s.arguments.iter().flatten() {
            type_names(t, &mut names);
        }
        type_names(&s.service, &mut names);
    }
    names
}

/// The methods a service declaration lists: written out, or those of the service type a
/// name resolves to among `definitions`.
fn own_methods<'a>(
    definitions: &BTreeMap<&str, &'a TypeExpression>,
    service: &'a TypeExpression,
) -> Result<&'a [(String, TypeExpression)], ReadError> {
    let mut t = service;
    // A chain longer than there are definitions repeats one.
    for _ in 0..=definitions.len() {
        match &t.kind {
            TypeKind::Service(methods) => return Ok(methods),
            TypeKind::Name(name) => match definitions.get(name.as_str()) {
                Some(d) => t = d,
                None => {
                    return Err(ReadError::new(t.span, Rejection::UnboundName(name.clone())));
                }
            },
            // At the declaration as written, not at the definition a name led to.
            _ => return Err(ReadError::new(service.span, Rejection::NotServiceType)),
        }
    }
    let TypeKind::Name(name) = &t.kind else {
        unreachable!("only a chain of names runs out")
    };
    Err(ReadError::new(
        t.span,
        Rejection::NotProductive(name.clone()),
    ))
}

/// The expansion of the description being read, `all`'s last, given `all`: it and every
/// description it imports, directly or indirectly, each after those it imports.
fn expand(all: &[Loaded]) -> Result<Description, ReadError> {
    let root = all.len() - 1;
    let index: BTreeMap<&str, usize> = all
        .iter()
        .enumerate()
        .map(|(i, l)| (l.location.as_str(), i))
        .collect();
    let definitions: Vec<Definition> = all
        .iter()
        .flat_map(|l| l.description.definitions.iter().cloned())
        .collect();
    // The first definition of each name, as the model's `lookup` finds it.
    let mut first: BTreeMap<&str, &TypeExpression> = BTreeMap::new();
    for l in all {
        for d in &l.description.definitions {
            first.entry(d.name.as_str()).or_insert(&d.type_expression);
        }
    }

    // Each description is self-contained: every name it uses, it or its imports define.
    let imports = Reachable::new(all, &index, |_| true);
    let mut definers: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, l) in all.iter().enumerate() {
        for d in &l.description.definitions {
            definers.entry(d.name.as_str()).or_default().push(i);
        }
    }
    for (i, l) in all.iter().enumerate() {
        let defined = |name: &str| {
            definers
                .get(name)
                .is_some_and(|ms| ms.iter().any(|&m| imports.reaches(i, m)))
        };
        if let Some((name, span)) = description_names(&l.description)
            .into_iter()
            .find(|(name, _)| !defined(name))
        {
            return Err(ReadError::new(span, Rejection::UnboundName(name.into())));
        }
    }

    // A description's methods come from the descriptions it reaches by `import service`
    // that declare a service of their own: it provides those. Each declaration's methods
    // are resolved once, when first asked for.
    let services = Reachable::new(all, &index, |service| service);
    let provides = |i: usize| {
        services
            .reached(i)
            .filter(|&m| all[m].description.service.is_some())
    };
    let mut resolved: Vec<Option<&[(String, TypeExpression)]>> = alloc::vec![None; all.len()];
    let mut methods_of = |i: usize| -> Result<Vec<&(String, TypeExpression)>, ReadError> {
        let mut methods = Vec::new();
        for m in provides(i) {
            let own = match resolved[m] {
                Some(own) => own,
                None => {
                    let s = all[m]
                        .description
                        .service
                        .as_ref()
                        .expect("it provides methods");
                    let own = own_methods(&first, &s.service)?;
                    resolved[m] = Some(own);
                    own
                }
            };
            methods.extend(own);
        }
        let mut seen = BTreeSet::new();
        for (name, t) in &methods {
            if !seen.insert(name.as_str()) {
                return Err(ReadError::new(
                    t.span,
                    Rejection::DuplicateMethod(name.clone()),
                ));
            }
        }
        Ok(methods)
    };
    for (i, l) in all.iter().enumerate() {
        for (service, location, span) in &l.imports {
            if !*service {
                continue;
            }
            let m = index[location.as_str()];
            if provides(m).next().is_none() {
                return Err(ReadError::new(
                    *span,
                    Rejection::ImportedServiceWithoutMethods(location.clone()),
                ));
            }
            if all[m]
                .description
                .service
                .as_ref()
                .is_some_and(|s| s.arguments.is_some())
            {
                return Err(ReadError::new(
                    *span,
                    Rejection::ImportedConstructor(location.clone()),
                ));
            }
        }
        methods_of(i)?;
    }

    let own = all[root].description.service.as_ref();
    let service = match all[root].imports.iter().find(|(service, ..)| *service) {
        None => own.cloned(),
        Some((_, _, import_span)) => {
            let span = own.map_or(*import_span, |s| s.service.span);
            Some(ServiceDeclaration {
                arguments: own.and_then(|s| s.arguments.clone()),
                service: TypeExpression {
                    kind: TypeKind::Service(methods_of(root)?.into_iter().cloned().collect()),
                    span,
                },
            })
        }
    };
    Ok(Description {
        imports: Vec::new(),
        definitions,
        service,
    })
}

/// The interface of the description at `root`, read from `files` with what it imports,
/// or why it is rejected: the model's `checkDescriptionIn`.
///
/// Each of its imports, direct or indirect, must be valid on its own (Section 5.3). As in
/// the model, an import is not read again for it: once the expansion of `root` is
/// accepted, only an import's own service declaration can make it invalid on its own, so
/// each is flattened beside the expansion's types and checked once
/// ([`interface::check`]'s `also`). The model's header says why, and states the claim that
/// this agrees with reading each again, `checkDescriptionInByReading`, which
/// `lake exe oracle` checks.
pub(crate) fn read(
    files: &dyn Files,
    root: &str,
    limits: &Limits,
    sources: &mut Sources,
) -> Result<Interface, ReadError> {
    // Resolved as an import's path is: an empty one names no file. One that normalizes to
    // the empty path, such as `.`, is asked for as the model asks for it.
    if root.is_empty() {
        return Err(ReadError::new(Span::default(), Rejection::EmptyPath));
    }
    let root = normalize(root);
    let all = load_all(files, &root, limits, sources)?;
    let also: Vec<&ServiceDeclaration> = all[..all.len() - 1]
        .iter()
        .filter_map(|l| l.description.service.as_ref())
        .collect();
    interface::check(&expand(&all)?, &also)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_form() {
        for (path, normal) in [
            ("a.did", "a.did"),
            ("./sub//a.did", "sub/a.did"),
            ("sub/../a.did", "a.did"),
            ("../shared/s.did", "../shared/s.did"),
            ("../../a/../b", "../../b"),
            ("a/../../b", "../b"),
            ("/../a", "/a"),
            ("/a/./b/", "/a/b"),
            ("a.did#x?y", "a.did#x?y"),
            (".", ""),
        ] {
            assert_eq!(normalize(path), normal, "{path}");
        }
    }

    #[test]
    fn offsets_that_do_not_fit_are_refused() {
        let mut sources = Sources::new(None);
        assert_eq!(sources.add("a.did", 10), Some(0));
        assert_eq!(sources.add("b.did", 5), Some(11));
        sources.next = usize::MAX - 5;
        assert_eq!(sources.add("c.did", 5), None);
        assert_eq!(sources.add("c.did", usize::MAX), None);
        assert_eq!(sources.texts.len(), 2);
        assert_eq!(sources.add("c.did", 4), Some(usize::MAX - 5));
    }

    #[test]
    fn resolution() {
        let span = Span::default();
        assert_eq!(resolve("main.did", "a.did", span).unwrap(), "a.did");
        assert_eq!(resolve("sub/x.did", "y.did", span).unwrap(), "sub/y.did");
        assert_eq!(resolve("lib/b.did", "../s.did", span).unwrap(), "s.did");
        assert_eq!(
            resolve("lib/b.did", "/abs/s.did", span).unwrap(),
            "/abs/s.did"
        );
        assert_eq!(
            resolve("main.did", "", span).unwrap_err().rejection(),
            &Rejection::EmptyPath
        );
    }
}
