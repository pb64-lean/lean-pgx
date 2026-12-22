#!/usr/bin/env bash
set -euo pipefail
for file in "$@"; do
  case "$file" in
    */positional.pgir.json) positional=$file ;;
    */positional.catalog.json) catalog=$file ;;
    */declared.pgir.json) declared=$file ;;
    */quickstart_db.pgir.json) generated=$file ;;
  esac
done
cmp "$declared" "$generated"
grep -q '"name": "arg1"' "$positional"
grep -q '"cardinality": "many"' "$positional"
grep -q '"name": "users"' "$positional"
grep -Fxq '[["app","users","pg_catalog",null]]' "$catalog"
