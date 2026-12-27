import AINew.Simulation.RouteBInvariant
import AINew.Tests.RouteA
import AINew.Simulation.RouteB

open AINew.Machine.Counter
open AINew.Machine.Tokens
open AINew.Model.LinearAttention
open AINew.Simulation.RouteB

/-- With no increments and no decrements, the decision value is negative. -/
example : decisionValue 0 0 = -(1 / 2 : ℚ) := by
  norm_num [decisionValue]

/-- One increment and no decrement gives a positive decision value. -/
example : decisionValue 1 0 = 1 / 4 := by
  norm_num [decisionValue]

/-- The decision-value theorem proves the zero-counter case. -/
example :
    decisionValue 0 0 < 0 := by
  have result := decisionValue_bounds 0 0 0 (by omega)
  exact result.2.1 (by rfl)

/-- The decision-value theorem proves the positive-counter case. -/
example :
    0 < decisionValue 1 0 := by
  have result := decisionValue_bounds 1 0 1 (by omega)
  exact result.2.2 (by omega)

/-- A delta write with beta one half moves a zero slot halfway to the value one. -/
example :
    deltaWrite (1 : ℚ) (1 / 2)
      (fun _ : Unit => fun _ : Fin 2 => (0 : ℚ))
      (oneHotKey (0 : Fin 2))
      (fun _ : Unit => (1 : ℚ)) () 0 = 1 / 2 := by
  rw [deltaWrite_oneHot]
  norm_num

/-- The same one-hot write leaves all unselected slots unchanged. -/
example :
    deltaWrite (1 : ℚ) (1 / 2)
      (fun _ : Unit => fun _ : Fin 2 => (7 : ℚ))
      (oneHotKey (0 : Fin 2))
      (fun _ : Unit => (1 : ℚ)) () 1 = 7 := by
  rw [deltaWrite_oneHot]
  norm_num


open AINew.Simulation.RouteBInvariant
open AINew.Model.Decoder

/-- A direct increment instruction is selected by the Route-B score. -/
def routeBIncrementMachine : CounterMachine (Fin 1) (Fin 2) where
  start := 0
  instruction := fun _ => .increment 0 1

example :
    StrictWinner
      (scoreB routeBIncrementMachine 0 (fun _ => 0) (fun _ => 0))
      (.step 1 (.increment 0)) := by
  apply scoreB_strictWinner routeBIncrementMachine 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
  · intro counter
    simp
  · simp [nextToken, routeBIncrementMachine]

/-- An emit instruction is selected independently of the two delta memories. -/
def routeBEmitMachine : CounterMachine (Fin 1) (Fin 2) where
  start := 0
  instruction := fun _ => .emit 1

example :
    StrictWinner
      (scoreB routeBEmitMachine 0 (fun _ => 0) (fun _ => 0))
      (.step 1 .emit) := by
  apply scoreB_strictWinner routeBEmitMachine 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
  · intro counter
    simp
  · simp [nextToken, routeBEmitMachine]

/-- The two-head delta-rule transformer computes the same partial result as the counter machine. -/
example (input : Nat) :
    Decoder.run (compileB routeADoubleMachine 0)
      (canonicalDecodingConvention routeADoubleMachine) .bos
      (List.replicate input .input) =
    AINew.Machine.Counter.runInput routeADoubleMachine 0 input := by
  exact runEqB routeADoubleMachine 0 input

/-- The two-head delta-rule transformer and machine have identical halting domains. -/
example (input : Nat) :
    (Decoder.run (compileB routeADoubleMachine 0)
      (canonicalDecodingConvention routeADoubleMachine) .bos
      (List.replicate input .input)).Dom ↔
    (AINew.Machine.Counter.runInput routeADoubleMachine 0 input).Dom := by
  exact runDomB routeADoubleMachine 0 input


/-- The zero-counter decision remains negative after 128 paired writes. -/
example :
    decisionValue 128 128 < 0 := by
  have result := decisionValue_bounds 128 128 0 (by omega)
  exact result.2.1 (by rfl)

/-- A positive counter remains distinguishable after 128 paired writes,
even though the exact rational margin is exponentially small. -/
example :
    0 < decisionValue 129 128 := by
  have result := decisionValue_bounds 129 128 1 (by omega)
  exact result.2.2 (by omega)
