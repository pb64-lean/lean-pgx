# Assurance and trust

`lean-pgx` combines proof-checked Lean code with observations made by a real
PostgreSQL server and with ordinary generator/runtime software. It is important
to distinguish what the Lean kernel checks from what the system tests or
assumes.

## What Lean checks

For supported local refinements, generated code defines a predicate and a
validator that returns a proof-bearing subtype. `validate_sound` and
`validate_complete` certify that validator. Each emitted SQL CHECK also carries
a kernel-checked `SourceMeaning.Denotation`: an independent total recognizer
checks the original normalized PostgreSQL constraint text and validation flag,
and typed source elaboration is checked against the actual parser IR by
successful emission admission.

Generated `evaluateCheck<i>_source` proves acceptance by the actual evaluator
exactly when its source denotation accepts the exact scalarized fields.
`validPred_source` conjoins these SQL CHECK meanings and separately identified
storage refinements. Query environments transport original column names through
checked projection provenance. Native integer optimizations are tied to
`.toInt` meaning, including nullable UNKNOWN behavior. These guarantees cover
the admitted typed comparisons, preserving casts, three-valued Boolean forms,
and `char_length`, `btrim`, and `POSITION` operations; unsupported arithmetic and
numeric-literal forms are rejected rather than silently assigned a meaning.

`evaluateCheck<i>_observed` transports the same guarantee to explicit field
observations with exact codec/environment equality and PostgreSQL
representability: integer width, enum membership, and NUL-free text under the
UTF-8 size limit. PostgreSQL's interpretation of these leaf operations and
compatible deterministic effective collations remains an external boundary.
The generated Lean library is accepted only when its emitted certificates elaborate; no premise
asserts correctness of the whole parser or compiler.

For the relational layer, Lean checks definitions and theorems over the pure
finite state model. This includes duplicate-sensitive membership and the
generated propositions/specifications for the supported relational constraint
forms.

`TypmodLaws` gives the storage refinements independent character-count,
decimal-digit, integer-tick, and interval-field meanings. Numeric admission
requires legal base-10000 digits and no nonzero digits outside the display
scale or declared precision/scale. Temporal admission requires exact tick
alignment; interval admission additionally requires unchanged field coercion.
These are local no-rounding predicates, not a model of every server coercion
or its finite-range overflow checks. Array, range, multirange, and domain-array
NOT NULL laws compose the actual evaluator loops with those scalar meanings.

`CheckedConnection.attachment_contract` certifies actual session-then-catalog
execution on the capability's physical connection. `Session.success_trace`
establishes the ordered setting queries, accepted PostgreSQL major, UTF-8,
timezone, string-literal mode, and effective search path. Generation and
attachment both reject an active temporary namespace and verify `DateStyle`
(`ISO, MDY`), `IntervalStyle` (`postgres`), `bytea_output` (`hex`),
`extra_float_digits` (`1`), and `array_nulls` (`on`). `CatalogContract.Agrees`
specifies every normalized semantic descriptor and its exact type OID/array OID,
relation OID, and column attribute-number mapping. The final executable
comparison constructs this proof after the detailed diagnostic checks.

`CheckedQuery.checked_execution` composes that attachment evidence with actual
preparation and execution outcomes. It certifies exact SQL and descriptor
identity, parameter arity/type keys/OIDs, prepared and portal result descriptors,
result formats, physical origins, row counts, and ordered decoder correspondence.
The array-indexed result verifier requires the declared column count to fit in
`USize`; its proved definition is the actual native-index implementation.
`CheckedQuery.success_observations` adds per-field scalar meaning under explicit
selected-codec laws, including exact SQL NULL correspondence. Those laws concern
individual encoder/decoder fields, not correctness of attachment or execution.

The `AppDb.SourceQueryProof.execution_source_contract` generated-code regression
composes these execution and codec laws with all four original CHECK meanings
of a renamed query projection. Its checked field-index equalities tie those
meanings to the same decoded values and byte spans, preserving row order and
duplicates.

Production interpreters construct erased execution evidence from the outcomes
returned by their actual primitive calls. Session, attachment, and preparation
receipt constructors are private. An exception or a nonreturning primitive
does not produce a successful receipt. The proofs are success/safety contracts,
not termination, scheduler fairness, or cancellation-cleanup guarantees.

## Trusted and tested components

The current trusted computing boundary includes:

- PostgreSQL's SQL parser, analyzer, catalogs, descriptor behavior, and wire
  behavior;
- the pinned PostgreSQL binaries and Nix/Bazel execution environment;
- `pg-lean` protocol parsing, connection behavior, and codecs;
- catalog probe queries and version adapters;
- normalization from physical catalog data to symbolic IR;
- generator behavior outside the source/evaluator certificates, including
  unsupported type families and general query/projection semantics;
- field-level text/binary codec representations, generated codec scalarizations,
  and custom `ResolvedCodec` implementations;
- catalog-loader SQL execution, catalog-cell decoding, and normalization into
  the typed observations named in `Attachment.Command`; and
- operating-system I/O, asynchronous exception delivery, mutex/promise semantics,
  and the runtime/compiler's implementation of checked Lean code.

These components are exercised by unit, generation, compatibility, and live
PostgreSQL tests. Testing reduces risk but does not move them outside the trust
boundary.

## What attachment establishes

A successful generated `attach` establishes the session readback and complete
typed-catalog comparison contracts above. Interpreting those observations as a
single live PostgreSQL state requires truthful SQL/catalog primitives and a
stable catalog/session baseline across the reads. Attachment verifies supported
schema semantics and extension provenance and creates a database-indexed
capability with exact installation-local resolutions.

The first execution of each query verifies prepared parameter/result
descriptors. Every execution verifies portal columns before decoding. A cache
hit checks full SQL, parameter, result-column, and format identity; hash equality
alone is not trusted, including for manually supplied cache keys. Local refined
values are validated again while decoding.

Attachment is drift detection, not a proof about all rows, future catalog
states, PostgreSQL implementation correctness, or concurrent changes.

## What is not established

The current implementation does not establish:

- that PostgreSQL implements its documented semantics correctly;
- that a live database's rows are represented by a particular pure `State`;
- that relational `Holds` propositions are true of live data;
- that a query's result is the denotation of a generated relational AST;
- that concurrent DDL cannot race attachment checks;
- transaction, snapshot, isolation, trigger, or foreign-key action correctness;
- correctness of application-provided type codecs; or
- end-to-end formal verification from SQL source through network I/O.

Do not treat generated `At`, `OccAt`, `Holds`, or mutation propositions as live
database certificates. They are specification tools until an explicit
observation/certification mechanism is implemented.

## Axioms and assurance policy

Local subtype proofs are built from executable generated predicates; runtime
decoding does not insert an axiom asserting database validity.

`//lean:pgx_assurance` applies rules_lean's exact assurance policy to every
`Pgx` module reachable through the public facade and the opt-in runtime proof
modules. It pins the allowed standard
axioms, principal theorem statements, partial-definition inventory, absence of
unsafe/extern/opaque declarations, and native targets inherited from the
separately audited pg-lean/TLS dependency stack. Any change to that inventory
must update the reviewed policy explicitly. `lean-common-utils` audits the
shared digit, decimal, and ASCII helpers separately.

`//lean/Pgx/Constraint:source_assurance` separately pins the independent source
recognizer, actual parser admission, checked lowering, scalar evaluation, and
native integer comparison proofs. `//examples/app_db:source_assurance` audits
the actual generated modules and pins 38 source, observed-value, aggregate,
and query-composition statements. Their dependency closures use only
`propext`, `Classical.choice`, and `Quot.sound`. The audited partial parser and
printer routines propose syntax or output; the source recognizer and
certificate checks are total.

`//lean/Pgx/Constraint:typmod_assurance` pins 11 independent storage and
container-composition statements, their standard-axiom closures, and the
runtime helper implementation inventory.

The opt-in `PreparedLaws`, `SessionLaws`, `QueryLaws`, and `TypmodLaws` modules are not imported
by runtime consumers. The audit is a declaration and dependency check, not a
proof that trusted PostgreSQL, catalog observations, codecs, or runtime I/O
implement their intended semantics.

## Operational assumptions

After attachment, the caller must preserve the checked capability's invariants:

- use the same live physical connection generation throughout attachment,
  preparation, and execution; a closed or replaced connection is not a valid
  continuation of the receipt;
- keep the generated session settings intact;
- do not deallocate or replace cached generated statements through the raw
  connection;
- preserve the observed schema baseline, including type, collation, constraint,
  and physical identity metadata, across attachment and each checked query;
- rely on the PostgreSQL/channel leaf to apply Parse/Describe and Bind/Execute
  to the exact named statement and encoded parameter bytes on that connection;
  arbitrary use of internal cache-publication APIs is outside managed use; and
- close the underlying `Pg.Connection` according to application ownership.

Security issues involving these boundaries should be reported through
[`SECURITY.md`](../SECURITY.md).
