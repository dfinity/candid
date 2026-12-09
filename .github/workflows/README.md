# Workflow naming

One rule: **the filename is the identity, and `name:` is its Title Case
rendering.** Either can be derived from the other.

```
<subject>[-<qualifier>].yml
```

Subject first, always — including for release and publish workflows. Product
identifiers keep their own spelling (`didc`, `candid_ui`).

| file | `name:` | |
|---|---|---|
| `candid-ui-release.yml` | Candid UI Release | |
| `coq.yml` | Coq | removed once `lean/` covers it |
| `crates-publish.yml` | Crates Publish | |
| `dependencies.yml` | Dependencies | cargo-deny: licenses, bans and sources; RustSec advisories for every lockfile, also daily |
| `didc-release.yml` | Release | generated — see below |
| `rust-bench.yml` | Rust Bench | |
| `rust.yml` | Rust | removed once `crates/` replaces it |
| `tools.yml` | Tools | |

Subject-first is what groups related workflows together (`rust.yml` /
`rust-bench.yml`, `crates.yml` / `crates-publish.yml`) and it is what
`didc-release.yml` forces, so there is one pattern rather than one pattern plus
an exception.

## Jobs

- Job ids are kebab-case.
- **Omit `name:`** unless it says something the id does not — GitHub falls back
  to the id, so a `name:` that repeats it is duplicated state.
- The check name is what appears in a list of a dozen-plus entries on a pull
  request, so it has to stand alone. `coq` works; `build` does not.
- **No `:required` suffix.** GitHub already labels required checks in the merge
  box. Encoding it in the name duplicates settings that live elsewhere, and it
  drifted the last time it was tried — the marker sat on `license-check`, which
  was not required, while `rust`, which is, never carried it.

## Required checks

`rust` is the only required status check, and it is an **aggregate job** at the
bottom of `rust.yml` rather than a job that does work. It `needs:` the real jobs
and fails if any of them did. The same shape as `test:required` in
[icp-cli](https://github.com/dfinity/icp-cli)'s `test.yml`.

Two properties make it worth the extra job:

- It runs under `if: always()` with no condition, so it reports on every pull
  request — including ones where every job it watches was skipped. The required
  check therefore never depends on how GitHub scores a *skipped* job. (icp-cli's
  aggregate is additionally gated on its paths filter, so it does still rely on
  that; ours deliberately is not.)
- New work jobs are added to its `needs:` list and gate merging immediately, with
  no branch protection change. Only one context is ever configured.

It treats `skipped` as a pass, since that means the paths filter ruled the job
out. It does not gate on the `changes` job: the work jobs fall open when
detection fails, so the work still ran, and `detect changes` going red is the
signal on its own.

`rust.yml` must not use a workflow-level `paths:` filter — see the comment at the
top of that file.

Workflows added for the rewrite (`crates`, `lean`, `conformance`) should **not**
be required. [REWRITE.md](../../REWRITE.md) depends on work in those directories
being allowed to be broken; making their checks gate merges would contradict it.
Promote them individually at v1 by adding an aggregate of their own.

The `advisories` jobs in `dependencies.yml` should not be required either. A
newly published advisory turns them red without any change in the pull request,
so requiring them would block unrelated merges until the dependency is fixed.

## `didc-release.yml` is generated

It is written by [dist](https://opensource.axo.dev/cargo-dist/) from
[`dist-workspace.toml`](../../dist-workspace.toml). Do not edit it; run
`dist generate` after changing that config.

Two things follow:

- The **filename** comes from `tag-namespace`, which is also the release tag
  prefix (`didc-vX.Y.Z`). `tag-namespace = "didc"` produces
  `didc-release.yml`. It cannot be set independently of the tag scheme.
- The **`name:` field** is not configurable at all; dist always emits
  `name: Release`. This is the one place the filename/`name:` mapping above does
  not hold.
