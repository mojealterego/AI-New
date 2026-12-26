import AINew.Simulation.RouteAInvariant
import AINew.Simulation.RouteA

open AINew.Machine.Counter
open AINew.Model.Decoder
open AINew.Machine.Tokens
open AINew.Simulation.RouteA

/-- One-counter program: emit twice for every input unit, then halt. -/
def routeADoubleMachine : CounterMachine (Fin 1) (Fin 4) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 3 1
    else if label = 1 then .emit 2
    else if label = 2 then .emit 0
    else .halt

/-- A zero counter selects the zero branch and performs no decrement. -/
example :
    nextToken routeADoubleMachine
      { label := 0, counters := fun _ => 0, output := 0 } =
      some (.step 3 .noop) := by
  simp [nextToken, routeADoubleMachine]

/-- A positive counter selects the decrement branch. -/
example :
    nextToken routeADoubleMachine
      { label := 0, counters := fun _ => 1, output := 0 } =
      some (.step 1 (.decrement 0)) := by
  simp [nextToken, routeADoubleMachine]

/-- Route A assigns logit one to the zero branch for a zero counter. -/
example :
    score routeADoubleMachine 0 (fun _ => 0) (.step 3 .noop) = 1 := by
  rw [score_eq_nextToken]
  simp [nextToken, routeADoubleMachine]

/-- Route A assigns logit one to the positive branch for a positive counter. -/
example :
    score routeADoubleMachine 0 (fun _ => 1) (.step 1 (.decrement 0)) = 1 := by
  rw [score_eq_nextToken]
  simp [nextToken, routeADoubleMachine]

/-- The selected zero-branch token strictly beats every other vocabulary item. -/
example :
    StrictWinner (score routeADoubleMachine 0 (fun _ => 0))
      (.step 3 .noop) := by
  apply score_strictWinner
  simp [nextToken, routeADoubleMachine]

/-- The ReLU zero-test gadget maps zero to one. -/
example :
    zeroFeature routeADoubleMachine 0 (fun _ => 0) 0 = 1 := by
  simp [zeroFeature, testValue, testedCounter, routeADoubleMachine]

/-- The ReLU zero-test gadget maps a positive counter to zero. -/
example :
    zeroFeature routeADoubleMachine 0 (fun _ => 1) 0 = 0 := by
  simp [zeroFeature, testValue, testedCounter, routeADoubleMachine]


/-- After reading the unary input token, the vanilla memory stores counter zero as one. -/
example :
    ((attentionHead routeADoubleMachine 0).write
      (emptyMemory (Key := Fin 1) (Value := Unit))
      (embedding routeADoubleMachine 0 .input)).state () 0 = 1 := by
  have written := headWrite_state routeADoubleMachine 0
    (emptyMemory (Key := Fin 1) (Value := Unit))
    (fun _ => 0) (by intro counter; simp [emptyMemory])
    .input (by trivial) 0
  simpa [MachineToken.operation, Operation.apply, Function.update] using written

/-- The actual vanilla head readout after the input prompt equals the tested counter value. -/
example :
    ((attentionHead routeADoubleMachine 0).readout
      ((attentionHead routeADoubleMachine 0).write
        (emptyMemory (Key := Fin 1) (Value := Unit))
        (embedding routeADoubleMachine 0 .input))
      (embedding routeADoubleMachine 0 .input)) () = 1 := by
  have readout := headReadout_testValue routeADoubleMachine 0
    (emptyMemory (Key := Fin 1) (Value := Unit))
    (fun _ => 0)
    (by intro counter; simp [emptyMemory])
    .input (by trivial)
  simpa [testValue, testedCounter, routeADoubleMachine,
    MachineToken.operation, Operation.apply, Function.update] using readout


/-- The concrete single-layer forward pass stores the input counter in vanilla memory. -/
example :
    (((routeALayer routeADoubleMachine 0).forward
      (fun _ => emptyMemory (Key := Fin 1) (Value := Unit))
      (embedding routeADoubleMachine 0 .input)).1 ()).state () 0 = 1 := by
  have represented := routeALayer_forward_represents routeADoubleMachine 0
    (fun _ => emptyMemory (Key := Fin 1) (Value := Unit))
    (fun _ => 0)
    (by intro counter; simp [emptyMemory])
    .input (by trivial)
  exact represented.1 0

/-- The concrete layer output exposes the tested counter in the readout residual coordinate. -/
example :
    ((routeALayer routeADoubleMachine 0).forward
      (fun _ => emptyMemory (Key := Fin 1) (Value := Unit))
      (embedding routeADoubleMachine 0 .input)).2 .readout = 1 := by
  have represented := routeALayer_forward_represents routeADoubleMachine 0
    (fun _ => emptyMemory (Key := Fin 1) (Value := Unit))
    (fun _ => 0)
    (by intro counter; simp [emptyMemory])
    .input (by trivial)
  rw [represented.2]
  simp [residualVector, testValue, testedCounter, routeADoubleMachine,
    MachineToken.operation, Operation.apply, Function.update]


/-- The compiled transformer's first generated token is the machine's positive branch. -/
example :
    StrictWinner
      ((compile routeADoubleMachine 0).logits
        ((compile routeADoubleMachine 0).feed
          ((fun _ => emptyMemory (Key := Fin 1) (Value := Unit)), fun _ => 0)
          .input))
      (.step 1 (.decrement 0)) := by
  exact compile_logits_strictWinner routeADoubleMachine 0
    (fun _ => emptyMemory (Key := Fin 1) (Value := Unit))
    (fun _ => 0)
    (fun _ => 0)
    (by intro counter; simp [emptyMemory])
    .input
    (by trivial)
    (by
      simp [nextToken, routeADoubleMachine, MachineToken.label,
        MachineToken.operation, Operation.apply, Function.update])

/-- The generated positive-branch token receives logit one in the compiled transformer. -/
example :
    ((compile routeADoubleMachine 0).logits
      ((compile routeADoubleMachine 0).feed
        ((fun _ => emptyMemory (Key := Fin 1) (Value := Unit)), fun _ => 0)
        .input))
      (.step 1 (.decrement 0)) = 1 := by
  rw [compile_logits_after_step routeADoubleMachine 0
    (fun _ => emptyMemory (Key := Fin 1) (Value := Unit))
    (fun _ => 0) (fun _ => 0)
    (by intro counter; simp [emptyMemory])
    .input (by trivial)]
  rw [score_eq_nextToken]
  simp [nextToken, routeADoubleMachine, MachineToken.label,
    MachineToken.operation, Operation.apply, Function.update]


open AINew.Simulation.RouteAInvariant

/-- Route A has the same unbounded partial result as the counter-machine evaluator. -/
example (input : Nat) :
    Decoder.run (compile routeADoubleMachine 0)
      (canonicalDecodingConvention routeADoubleMachine) .bos
      (List.replicate input .input) =
    AINew.Machine.Counter.runInput routeADoubleMachine 0 input := by
  exact AINew.Simulation.RouteAInvariant.run_eq routeADoubleMachine 0 input

/-- Route A halts exactly on the same inputs as its counter machine. -/
example (input : Nat) :
    (Decoder.run (compile routeADoubleMachine 0)
      (canonicalDecodingConvention routeADoubleMachine) .bos
      (List.replicate input .input)).Dom ↔
    (AINew.Machine.Counter.runInput routeADoubleMachine 0 input).Dom := by
  exact AINew.Simulation.RouteAInvariant.run_dom routeADoubleMachine 0 input
