#!/usr/bin/env bash
set -euo pipefail

migration="$TEST_TMPDIR/copy.sql"
printf '%s\n' "DO LANGUAGE E'plpgsql' 'BEGIN NULL; END; --\\'; COPY (SELECT 1) TO STDOUT;" > "$migration"
if output=$(examples/quickstart/quickstart "$@" --migration "$migration" 2>&1); then
  echo "quickstart accepted a client COPY migration" >&2
  exit 1
fi
[[ "$output" == *"migration $migration: client COPY"* ]] || { echo "$output" >&2; exit 1; }
