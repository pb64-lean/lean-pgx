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
  "https://github.com/pb64-lean/tls13-lean.git" @ "025ec49c68e3a6ef5f1745d3e3e52258b44a54c7"

require «pg-lean» from git
  "https://github.com/pb64-lean/pg-lean.git" @ "0e64ec3b5a895ffcde83530d8e22da10317aaeef"

@[default_target]
lean_lib «Pgx» where
  srcDir := "lean"
  roots := #[`Pgx]
