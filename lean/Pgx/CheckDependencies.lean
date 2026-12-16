module

public import Pgx.IR

namespace Pgx.CheckDependencies

/-- PostgreSQL may omit a visible type's schema in pg_get_constraintdef.
Read the CHECK's normal type dependencies, excluding the automatic dependency
on its owning domain. Only numeric OIDs cross this query boundary. -/
public def sql (alias : String) : String :=
  "pg_catalog.array_to_string(ARRAY(SELECT DISTINCT dep.refobjid " ++
  "FROM pg_catalog.pg_depend AS dep " ++
  "WHERE dep.classid = 'pg_catalog.pg_constraint'::pg_catalog.regclass " ++
  s!"AND dep.objid = {alias}.oid AND {alias}.contype = 'c' AND dep.deptype = 'n' " ++
  "AND dep.refclassid = 'pg_catalog.pg_type'::pg_catalog.regclass), ',')"

/-- Resolve against the full type catalog before comparing across installations. -/
public def resolve (oids : String) (lookup : String → Except ε TypeRef) :
    Except ε (Array TypeKey) := do
  if oids.isEmpty then return #[]
  let keys ← (oids.splitOn ",").mapM fun oid => return (← lookup oid).key
  return canonicalTypeDependencies keys.toArray

end Pgx.CheckDependencies
