import Lake
open Lake DSL

/-!
Lake provides the editor project model and a developer build. Bazel remains
the authoritative build system.
-/

package «lean-pgx» where
  version := v!"0.1.0"
  description := "Checked Lean 4 types and query runners generated from PostgreSQL"
  keywords := #["postgresql", "database", "code-generation", "bazel"]
  homepage := "https://github.com/pb64-lean/lean-pgx"
  license := "Apache-2.0"
  leanOptions := #[⟨`experimental.module, true⟩]

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @ "a7077f0071de8abedc724d968f60d0c770a4b227"

require «pg-lean» from git
  "https://github.com/pb64-lean/pg-lean.git" @ "06dbb73bb184d9da506976208fe52c8a08280035"

@[default_target]
lean_lib «Pgx» where
  srcDir := "lean"
  roots := #[`Pgx]
