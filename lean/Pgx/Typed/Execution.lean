module

public section

namespace Pgx.Typed.Execution

variable {Command : Type} {Outcome : Command → Type} {α β : Type}

/-- Finite checked control flow interpreted by the production effect driver. -/
inductive Program (Command : Type) (Outcome : Command → Type) (α : Type) where
  | done (value : α)
  | call (command : Command) (next : Outcome command → Program Command Outcome α)

@[expose] def Program.bind (program : Program Command Outcome α)
    (next : α → Program Command Outcome β) : Program Command Outcome β :=
  match program with
  | .done value => next value
  | .call command cont => .call command fun outcome => (cont outcome).bind next

instance : Monad (Program Command Outcome) where
  pure := .done
  bind := Program.bind

structure Event (Command : Type) (Outcome : Command → Type) where
  command : Command
  outcome : Outcome command

inductive Executes : Program Command Outcome α → List (Event Command Outcome) → α → Prop where
  | done : Executes (.done value) [] value
  | call {command : Command} {next : Outcome command → Program Command Outcome α}
      {outcome : Outcome command} : Executes (next outcome) tail value →
      Executes (.call command next) (⟨command, outcome⟩ :: tail) value

private def Program.interpretFrom [Monad m]
    (invoke : (command : Command) → m (Outcome command))
    (root program : Program Command Outcome α)
    (certify : ∀ value, (∃ trace, Executes program trace value) →
      ∃ trace, Executes root trace value)
    (finish : (value : α) → (∃ trace, Executes root trace value) → β) : m β :=
  match program with
  | .done value => pure (finish value (certify value ⟨[], .done⟩))
  | .call command next => do
      let outcome ← invoke command
      Program.interpretFrom invoke root (next outcome) (fun value evidence => by
        obtain ⟨trace, executed⟩ := evidence
        exact certify value ⟨⟨command, outcome⟩ :: trace, .call executed⟩) finish

/-- Certificates use actual returned outcomes and erase at runtime. The pure
terminal projection does not add a dependent asynchronous task around an owner.
An effect that throws or never returns yields no successful certificate. -/
def Program.interpretWith [Monad m]
    (invoke : (command : Command) → m (Outcome command))
    (program : Program Command Outcome α)
    (finish : (value : α) → (∃ trace, Executes program trace value) → β) : m β :=
  Program.interpretFrom invoke program program (fun _ evidence => evidence) finish

def Program.interpret [Monad m]
    (invoke : (command : Command) → m (Outcome command))
    (program : Program Command Outcome α) :
    m { value : α // ∃ trace, Executes program trace value } :=
  program.interpretWith invoke (fun value evidence => ⟨value, evidence⟩)

theorem executes_done_iff :
    Executes (.done value : Program Command Outcome α) trace result ↔
      trace = [] ∧ result = value := by
  constructor
  · intro executed; cases executed; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done

theorem executes_call_iff (command : Command)
    (next : Outcome command → Program Command Outcome α) :
    Executes (.call command next) trace value ↔
      ∃ outcome tail, trace = ⟨command, outcome⟩ :: tail ∧
        Executes (next outcome) tail value := by
  constructor
  · intro executed; cases executed with
    | call continuation => exact ⟨_, _, rfl, continuation⟩
  · rintro ⟨outcome, tail, rfl, continuation⟩; exact .call continuation

@[expose] def Program.TraceChecks
    (post : List (Event Command Outcome) → α → Prop)
    (before : List (Event Command Outcome)) : Program Command Outcome α → Prop
  | .done value => post before value
  | .call command next => ∀ outcome,
      (next outcome).TraceChecks post (before ++ [⟨command, outcome⟩])

theorem traceChecks_result {program : Program Command Outcome α}
    {trace before : List (Event Command Outcome)} {result : α}
    {post : List (Event Command Outcome) → α → Prop}
    (checked : program.TraceChecks post before)
    (executed : Executes program trace result) : post (before ++ trace) result := by
  induction executed generalizing before with
  | done => simpa only [Program.TraceChecks, List.append_nil] using checked
  | call _ ih => simpa [List.append_assoc] using ih (checked _)

end Pgx.Typed.Execution
