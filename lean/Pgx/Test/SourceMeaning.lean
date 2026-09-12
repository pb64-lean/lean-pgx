module

meta import Pgx.Constraint.SourceEvaluation

open Pgx.Constraint

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

example : SourceSyntax.recognizes "CHECK (VALUE IS NOT NULL)"
    (.isNull true (.identifier ["value"])) true = true := by decide +kernel

example : SourceSyntax.recognizes "CHECK (char_length(VALUE) > 0)"
    (.binary .gt (.call ["char_length"] [.identifier ["value"]]) (.number "0"))
    true = true := by decide +kernel

example : SourceMeaning.truthMeaning
    { domain := some { key := { schema := "pg_catalog", name := "text", kind := .base } } }
    30 (.binary .gt (.call ["char_length"] [.identifier ["value"]]) (.number "0")) =
    some (.compare .gt (.charLength (.input .domain)) (.literal (some (.integer 0)))) :=
  by decide +kernel

example : SourceSyntax.recognizes
    "CHECK (\"Enabled\" IS NULL OR NOT enabled AND value >= (-7)::smallint) NOT VALID"
    (.binary .or (.isNull false (.identifier ["Enabled"]))
      (.binary .and (.unary .not (.identifier ["enabled"]))
        (.binary .ge (.identifier ["value"])
          (.cast (.unary .minus (.number "7")) { parts := ["smallint"] }))))
    false = true := by decide +kernel

example : SourceMeaning.Truth.eval (fun _ => none)
    (.or (.compare .eq (.input (.column "nullable")) (.literal (some (.integer 1))))
      (.constant (some false))) = .ok none := rfl

example : SourceMeaning.Truth.eval (fun _ => none)
    (.and (.constant none) (.constant (some false))) = .ok (some false) := rfl

example : SourceMeaning.Truth.eval (fun _ => none)
    (.boolean (.literal (some (.integer 1)))) = .error .invalidOperand := rfl

example : ¬ SourceMeaning.accepts (.error .invalidOperand) := by intro impossible; exact impossible

public def main : IO Unit := pure ()
