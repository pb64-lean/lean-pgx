module

public import Pgx.Typed.Descriptors

public section

namespace Pgx

deriving instance DecidableEq for Constraint.ScalarKind, Constraint.ScalarType,
  Constraint.Literal, Constraint.ValueExpr, Constraint.TruthExpr,
  IndexKeyElementIR, ExclusionElementIR, ConstraintIR, IndexIR, ViewIR,
  RoutineArgIR, RoutineResultColumnIR, RoutineIR

namespace Typed

deriving instance DecidableEq for StaticColumnDesc, StaticRelationDesc

namespace CatalogContract

/-- Typed leaves observed by the live SQL loaders. Cell decoding, PostgreSQL
catalog interpretation, and normalization are the external observation boundary. -/
structure RelationObservation where
  descriptor : StaticRelationDesc
  oid : UInt32
  attnums : Array UInt16

structure Observation where
  types : Array TypeObservation
  relations : Array RelationObservation
  constraints : Array Pgx.ConstraintIR
  indexes : Array Pgx.IndexIR
  views : Array Pgx.ViewIR
  routines : Array Pgx.RoutineIR
  extensions : Array (String × String)
  ownership : Array (Pgx.TypeKey × String)

@[expose] def Every (values : Array α) (property : α → Prop) : Prop :=
  ∀ value ∈ values.toList, property value

instance (values : Array α) (property : α → Prop) [DecidablePred property] :
    Decidable (Every values property) := inferInstanceAs (Decidable (∀ value ∈ values.toList, property value))

@[expose] def UniqueKeys [DecidableEq κ] (key : α → κ) (values : Array α) : Prop :=
  (values.toList.map key).Pairwise (· ≠ ·)

instance [DecidableEq κ] (key : α → κ) (values : Array α) :
    Decidable (UniqueKeys key values) := inferInstanceAs
      (Decidable ((values.toList.map key).Pairwise (· ≠ ·)))

def candidates [DecidableEq κ] (key : α → κ) (identity : κ) (values : Array α) : Array α :=
  values.filter fun value => decide (key value = identity)

/-- Exactly one observation of each identity, with equality of all normalized
semantic fields. Unrelated observations are permitted only by the caller. -/
@[expose] def Covers [DecidableEq κ] [DecidableEq β] (key : α → κ) (normalize : α → β)
    (expected actual : Array α) : Prop :=
  UniqueKeys key expected ∧ Every expected fun want =>
    (candidates key (key want) actual).map normalize = #[normalize want]

instance [DecidableEq κ] [DecidableEq β] (key : α → κ) (normalize : α → β)
    (expected actual : Array α) : Decidable (Covers key normalize expected actual) := by
  unfold Covers
  infer_instance

@[expose] def Exact [DecidableEq κ] [DecidableEq β] (key : α → κ) (normalize : α → β)
    (expected actual : Array α) : Prop :=
  actual.size = expected.size ∧ Covers key normalize expected actual

instance [DecidableEq κ] [DecidableEq β] (key : α → κ) (normalize : α → β)
    (expected actual : Array α) : Decidable (Exact key normalize expected actual) := by
  unfold Exact
  infer_instance

def canonicalColumn (column : StaticColumnDesc) : StaticColumnDesc :=
  { column with collation := canonicalCollation column.collation }

def canonicalRelation (relation : StaticRelationDesc) : StaticRelationDesc :=
  { relation with columns := relation.columns.map canonicalColumn }

def sortedStrings (values : Array String) : Array String :=
  values.toList.mergeSort (fun left right => compare left right == .lt) |>.toArray

def canonicalConstraint (value : Pgx.ConstraintIR) : Pgx.ConstraintIR :=
  { value with
    -- The expression is derived at generation. Compare its catalog source
    -- and resolved type dependencies, both observed independently at attach.
    localExpression := none
    foreignKeyDeleteSetColumns := sortedStrings value.foreignKeyDeleteSetColumns }

def canonicalIndex (value : Pgx.IndexIR) : Pgx.IndexIR :=
  { value with includedColumns := sortedStrings value.includedColumns }

def semanticIndexes (values : Array Pgx.IndexIR) : Array Pgx.IndexIR :=
  values.filter fun value => value.unique || value.primary || value.exclusion

@[expose] def TypeResolution (observed : Observation) (resolved : ResolvedType) : Prop :=
  (candidates (·.descriptor.key) resolved.expected.key observed.types).map
      (fun value => (value.descriptor.canonical, value.oid, value.arrayOid)) =
    #[(resolved.expected.canonical, resolved.oid, resolved.arrayOid)]

instance (observed : Observation) (resolved : ResolvedType) :
    Decidable (TypeResolution observed resolved) := by unfold TypeResolution; infer_instance

@[expose] def RelationResolution (observed : Observation) (resolved : ResolvedRelation) : Prop :=
  resolved.columns.map (·.expected) = resolved.expected.columns ∧
  Every resolved.columns (fun column => 0 < column.attnum.toNat) ∧
  (resolved.columns.toList.map (·.attnum.toNat)).Pairwise (· < ·) ∧
  (candidates (·.descriptor.key) resolved.expected.key observed.relations).map
      (fun value => (canonicalRelation value.descriptor, value.oid, value.attnums)) =
    #[(canonicalRelation resolved.expected, resolved.oid, resolved.columns.map (·.attnum))]

instance (observed : Observation) (resolved : ResolvedRelation) :
    Decidable (RelationResolution observed resolved) := by unfold RelationResolution; infer_instance

@[expose] def ExtensionsMatch (db : DatabaseDesc) (observed : Observation) : Prop :=
  Covers Prod.fst id db.requiredExtensions observed.extensions ∧
  UniqueKeys (·.extension) db.extensionCodecPackages ∧
  UniqueKeys id (db.extensionCodecPackages.flatMap (·.types)) ∧
  Every db.extensionCodecPackages fun package =>
    candidates Prod.fst package.extension db.requiredExtensions = #[(package.extension, package.version)] ∧
    package.importModule.isEmpty = false ∧ package.types.isEmpty = false ∧
    Every package.types fun key =>
      (candidates (·.key) key db.types).size = 1 ∧
      candidates Prod.fst key observed.ownership = #[(key, package.extension)]

instance (db : DatabaseDesc) (observed : Observation) :
    Decidable (ExtensionsMatch db observed) := by unfold ExtensionsMatch; infer_instance

/-- The generated descriptor's entire attachment contract, with exact physical
type/relation/column resolutions, not a premise about a validator's answer. -/
@[expose] def Agrees (db : DatabaseDesc) (observed : Observation) (catalog : ResolvedCatalog db) : Prop :=
  catalog.types.map (·.expected) = db.types ∧
  catalog.relations.map (·.expected) = db.relations ∧
  UniqueKeys (·.key) db.types ∧ UniqueKeys (·.key) db.relations ∧
  Every catalog.types (TypeResolution observed) ∧
  Every catalog.relations (RelationResolution observed) ∧
  Exact (·.key) canonicalConstraint db.constraints observed.constraints ∧
  Exact (·.key) canonicalIndex (semanticIndexes db.indexes) (semanticIndexes observed.indexes) ∧
  Exact (·.relation) id db.views observed.views ∧
  Exact (·.key) id db.routines observed.routines ∧
  ExtensionsMatch db observed

instance (db : DatabaseDesc) (observed : Observation) (catalog : ResolvedCatalog db) :
    Decidable (Agrees db observed catalog) := by unfold Agrees; infer_instance

/-- A fail-closed final comparison following the detailed diagnostic checks.
Its proposition independently names each field and physical mapping. -/
def certify (db : DatabaseDesc) (observed : Observation) (catalog : ResolvedCatalog db) :
    Except Error { value : ResolvedCatalog db // Agrees db observed value } :=
  if agreement : Agrees db observed catalog then .ok ⟨catalog, agreement⟩
  else .error (.schemaDrift "catalog attachment contract disagrees with observed metadata")

theorem certify_success {db : DatabaseDesc} {observed : Observation}
    {catalog : ResolvedCatalog db} {checked : { value : ResolvedCatalog db // Agrees db observed value }}
    (success : certify db observed catalog = .ok checked) :
    checked.val = catalog ∧ Agrees db observed catalog := by
  unfold certify at success
  split at success
  · cases success; exact ⟨rfl, ‹_›⟩
  · contradiction

theorem certify_exists_iff (db : DatabaseDesc) (observed : Observation)
    (catalog : ResolvedCatalog db) :
    (∃ checked, certify db observed catalog = .ok checked) ↔ Agrees db observed catalog := by
  constructor
  · rintro ⟨checked, success⟩; exact (certify_success success).2
  · intro agrees; exact ⟨⟨catalog, agrees⟩, by simp [certify, agrees]⟩

end CatalogContract
end Typed
end Pgx
