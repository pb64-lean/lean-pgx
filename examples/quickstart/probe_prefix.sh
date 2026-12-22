#!/usr/bin/env bash
set -euo pipefail

IFS= read -r url
out="$TEST_TMPDIR/probe"
probe=(lean/Pgx/Codegen/pgx_codegen --probe-only
  --canonical-major "$PGX_EXPECTED_SERVER_MAJOR" --server-major 17 --server-major 18 --schema app
  --manifest examples/quickstart/queries/queries.json
  --query-name GetUser --query-file examples/quickstart/queries/get_user.sql
  --ir-out "$out/ir" --contract-out "$out/contract" --compatibility-out "$out/compatibility")
if output=$("${probe[@]}" "$@" --module-prefix Type <<<"$url" 2>&1); then
  echo "probe accepted a bare keyword prefix" >&2
  exit 1
fi
[[ "$output" == *'invalid generated module prefix "Type": Type is a Lean keyword'* ]] || { echo "$output" >&2; exit 1; }
[[ ! -e "$out" ]] || { echo "rejected probe wrote outputs" >&2; exit 1; }

# CREATE SCHEMA would fail here if the rejected probe had replayed the migration.
"${probe[@]}" "$@" --module-prefix Acme.Type <<<"$url"
[[ -s "$out/ir" && -s "$out/contract" && -s "$out/compatibility" ]]

# The catalog observer executes after migration in a read-only transaction.
# Reuse the migrated schema without replaying the CREATE statements.
echo 'DELETE FROM app.users RETURNING id' > "$out/write.sql"
if output=$("${probe[@]}" --url - --module-prefix Acme.Type \
    --catalog-query "$out/write.sql" "$out/results" <<<"$url" 2>&1); then
  echo "catalog query accepted a write" >&2
  exit 1
fi
[[ "$output" == *read-only* && ! -e "$out/results" ]] || { echo "$output" >&2; exit 1; }
