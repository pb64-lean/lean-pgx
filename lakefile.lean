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
  "https://github.com/pb64-lean/tls13-lean.git" @ "312608d9c8d11cab91c4f7af35839dff1dd37536"

require «pg-lean» from git
  "https://github.com/pb64-lean/pg-lean.git" @ "6893e380118bd23811f8eb8c7f323efe10931758"

require «lean-common-utils» from git
  "https://github.com/pb64-lean/lean-common-utils.git" @ "1127e3438dcabe2920224714008a75466d5ea123"

@[default_target]
lean_lib «Pgx» where
  srcDir := "lean"
  roots := #[`Pgx]
