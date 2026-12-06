# Contributing to lean-pgx

Thank you for helping improve `lean-pgx`. The project is pre-release, so a
change may refine both implementation and public API, but compatibility and
migration consequences should be made explicit.

Participation is governed by the [Code of Conduct](CODE_OF_CONDUCT.md).
Security-sensitive reports belong in the private channel described in
[SECURITY.md](SECURITY.md), not a public issue.

## Development setup

Clone `lean-pgx` and use a Linux or macOS POSIX host with Bazel directory
runfiles enabled. Install Bazel or Bazelisk, Nix, and Bash. The root
`MODULE.bazel` pins its Lean dependencies to public GitHub archives and
registers the Nix-backed Lean 4.35.0 toolchain. For editor support, install
the toolchain named by [`lean-toolchain`](lean-toolchain).

Run the authoritative checks from the repository root:

```sh
bazel build --lockfile_mode=error //...
bazel test --lockfile_mode=error //... --test_output=errors
```

Changes to Bazel rules, module extensions, repository labels, or public build
APIs must also pass the separately rooted dependency-mode fixture (it is
excluded from the parent workspace by `.bazelignore`):

```sh
(cd integration/downstream && \
  bazel build --lockfile_mode=error :widget_db && \
  bazel test --lockfile_mode=error //... --test_output=errors)
```

Update the committed lockfiles after intentional Bazel module or extension
dependency changes. Run the builds below, then review both lockfile diffs.

```sh
bazel build --lockfile_mode=update //...
(cd integration/downstream && bazel build --lockfile_mode=update :widget_db)
```

Use the pinned Lean 4.35.0 toolchain for Lake builds. Lake resolves its public
Git dependencies from `lake-manifest.json`. Bazel also checks code generation,
transient PostgreSQL lifecycle, and compatibility fixtures.

```sh
nix --extra-experimental-features nix-command shell \
  --file ./nix/default.nix lean4_upstream_std --command lake build
```

## Change guidelines

- Add focused tests for parser, IR, generator, runtime, or proof changes.
- Add or extend a live fixture when behavior depends on real PostgreSQL
  catalogs, statement descriptors, DDL, or wire values.
- Do not hand-edit generated Lean or `.pgir.json` outputs; change the probe,
  IR, or emitter and regenerate them through Bazel.
- Keep symbolic catalog identities free of installation-local OIDs.
- Reject unsupported semantics explicitly instead of silently weakening a
  generated type or proposition.
- Update the support matrix, reference docs, and changelog when a public
  contract changes.
- Keep code-generation actions hermetic: all migrations, queries, executables,
  and lifecycle tools must be declared inputs.

Prefer small commits that leave the build green. A pull request should explain
the contract being changed, the PostgreSQL versions exercised, and which
tests establish the new behavior.

## Documentation

Public Bazel attributes belong in
[`docs/reference/bazel-rules.md`](docs/reference/bazel-rules.md), manifest
changes in [`docs/reference/manifest.md`](docs/reference/manifest.md), and
support limitations in [`docs/support.md`](docs/support.md). Record durable,
cross-cutting architecture choices as a short design decision in
[`docs/design/`](docs/design/).

## Licensing

By contributing, you agree that your contributions are licensed under the
[Apache License 2.0](LICENSE).
