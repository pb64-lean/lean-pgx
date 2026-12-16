import Acme.Prop
import Acme.Sort
import Acme.StateRefT
import Acme.Type

def main : IO Unit := do
  assert! Acme.Prop.Queries.Prop.spec.name == "Prop"
  assert! Acme.Sort.Queries.Sort.spec.name == "Sort"
  assert! Acme.StateRefT.Queries.StateRefT.spec.name == "StateRefT"
  assert! Acme.Type.Queries.Type.spec.name == "Type"
