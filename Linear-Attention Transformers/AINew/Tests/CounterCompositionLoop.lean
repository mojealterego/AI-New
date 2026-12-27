import AINew.Machine.CounterCompositionLoop

open AINew.Machine.Counter
open AINew.Machine.CounterComposition
open AINew.Machine.CounterCompositionLoop

def transferLoopFirstMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt

def transferLoopSecondMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt

def transferLoopStores (source target : Nat) : TransferStores Nat Nat where
  first := fun counter => if counter = 0 then source else 0
  second := fun counter => if counter = 0 then target else 0

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).first 0 = 0 := by
  apply transferStores_first_zero
  rfl

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).second 0 = 5 + n := by
  apply transferStores_second_add

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).first 1 = 0 := by
  apply transferStores_first_other
  decide

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).second 1 = 0 := by
  apply transferStores_second_other
  decide

example (n : Nat) :
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      (2 * n)
      (linkedConfiguration (.first 0)
        (transferLoopStores n 5).first
        (transferLoopStores n 5).second
        7) =
    .fuelExhausted (linkedConfiguration (.first 0)
      (transferStores 0 0 n (transferLoopStores n 5)).first
      (transferStores 0 0 n (transferLoopStores n 5)).second
      7) :=
  runFuel_transfer_loop_one_short
    transferLoopFirstMachine transferLoopSecondMachine 0 0 0 n
    (transferLoopStores n 5) 7 rfl rfl

example (n : Nat) :
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      (2 * n + 1)
      (linkedConfiguration (.first 0)
        (transferLoopStores n 5).first
        (transferLoopStores n 5).second
        7) =
    .halted (linkedConfiguration (.second 0)
      (transferStores 0 0 n (transferLoopStores n 5)).first
      (transferStores 0 0 n (transferLoopStores n 5)).second
      7) := by
  simpa [transferLoopSecondMachine] using
    (runFuel_transfer_loop_status
      transferLoopFirstMachine transferLoopSecondMachine 0 0 0 n
      (transferLoopStores n 5) 7 rfl rfl)

example (n : Nat) :
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      (2 * n + 1)
      (linkedConfiguration (.first 0)
        (transferLoopStores n 5).first
        (transferLoopStores n 5).second
        7) =
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      0
      (linkedConfiguration (.second 0)
        (transferStores 0 0 n (transferLoopStores n 5)).first
        (transferStores 0 0 n (transferLoopStores n 5)).second
        7) := by
  apply runFuel_transfer_loop
  · rfl
  · rfl


/-! ## Full sequential component-trace composition example -/

def sequential_emit_first_machine : CounterMachine Nat Nat where
  start := 0
  instruction
    | 0 => .emit 1
    | _ => .halt

def sequential_increment_second_machine : CounterMachine Nat Nat where
  start := 0
  instruction
    | 0 => .increment 1 1
    | _ => .halt

def sequential_first_initial : Configuration Nat Nat where
  label := 0
  counters := fun counter => if counter = 0 then 2 else 0
  output := 0

def sequential_first_final : Configuration Nat Nat where
  label := 1
  counters := fun counter => if counter = 0 then 2 else 0
  output := 1

def sequential_transfer_stores : TransferStores Nat Nat :=
  transferStores 0 0 2
    { first := sequential_first_final.counters
      second := fun _ => 0 }

def sequential_second_initial : Configuration Nat Nat where
  label := 0
  counters := sequential_transfer_stores.second
  output := sequential_first_final.output

def sequential_second_final : Configuration Nat Nat where
  label := 1
  counters := fun counter =>
    if counter = 1 then sequential_second_initial.counters counter + 1
    else sequential_second_initial.counters counter
  output := sequential_second_initial.output

def sequential_first_trace :
    Steps sequential_emit_first_machine 1
      sequential_first_initial sequential_first_final := by
  refine Steps.tail ?_ (Steps.refl _)
  simp [step, sequential_emit_first_machine,
    sequential_first_initial, sequential_first_final]

def sequential_second_trace :
    Steps sequential_increment_second_machine 1
      sequential_second_initial sequential_second_final := by
  refine Steps.tail ?_ (Steps.refl _)
  simp [step, sequential_increment_second_machine,
    sequential_second_initial, sequential_second_final]

/--
The linked run composes: one Emit in the first component, the exact five-step
transfer of value two, and one increment in the second component. The global
output remains one after both components have executed.
-/
example :
    runFuel
      (composeMachine sequential_emit_first_machine
        sequential_increment_second_machine 0 0)
      (1 + ((2 * 2 + 1) + 1))
      (embedFirstConfiguration (fun _ => 0) sequential_first_initial) =
    .halted
      (embedSecondConfiguration sequential_transfer_stores.first
        sequential_second_final) := by
  exact runFuel_compose_halted
    sequential_emit_first_machine sequential_increment_second_machine
    0 0 2 1 1
    sequential_first_initial sequential_first_final
    sequential_first_trace
    rfl
    rfl
    (fun _ => 0)
    sequential_second_initial sequential_second_final
    rfl
    rfl
    rfl
    sequential_second_trace
    rfl


def sequential_pending_second_machine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .increment 1 0

def sequential_pending_second_initial : Configuration Nat Nat where
  label := 0
  counters := sequential_transfer_stores.second
  output := sequential_first_final.output

def sequential_pending_second_trace :
    Steps sequential_pending_second_machine 0
      sequential_pending_second_initial sequential_pending_second_initial :=
  Steps.refl _

/--
When the second component ends its supplied trace at an active instruction,
the exact composed budget reports FUEL_EXHAUSTED at that component state.
-/
example :
    runFuel
      (composeMachine sequential_emit_first_machine
        sequential_pending_second_machine 0 0)
      (1 + ((2 * 2 + 1) + 0))
      (embedFirstConfiguration (fun _ => 0) sequential_first_initial) =
    .fuelExhausted
      (embedSecondConfiguration sequential_transfer_stores.first
        sequential_pending_second_initial) := by
  exact runFuel_compose_exhausted
    sequential_emit_first_machine sequential_pending_second_machine
    0 0 2 1 0
    sequential_first_initial sequential_first_final
    sequential_first_trace
    rfl
    rfl
    (fun _ => 0)
    sequential_pending_second_initial sequential_pending_second_initial
    rfl
    rfl
    rfl
    sequential_pending_second_trace
    by decide


/-- The finite sequential traces produce a value in the linked machine's unbounded partial output. -/
example :
    sequential_second_final.output ∈
      runUntilHalt
        (composeMachine sequential_emit_first_machine
          sequential_increment_second_machine 0 0)
        (embedFirstConfiguration (fun _ => 0) sequential_first_initial) := by
  exact runUntilHalt_compose_mem
    sequential_emit_first_machine sequential_increment_second_machine
    0 0 2 1 1
    sequential_first_initial sequential_first_final
    sequential_first_trace
    rfl
    rfl
    (fun _ => 0)
    sequential_second_initial sequential_second_final
    rfl
    rfl
    rfl
    sequential_second_trace
    rfl


/-! ## Reverse simulation regressions for phase-confined component traces -/

example :
    FirstNamespaceTrace sequential_emit_first_machine
      sequential_increment_second_machine 0 0 (fun _ => 0)
      1 sequential_first_initial sequential_first_final :=
  (firstNamespaceTrace_iff_steps
    sequential_emit_first_machine sequential_increment_second_machine
    0 0 (fun _ => 0) 1 sequential_first_initial sequential_first_final).2
    sequential_first_trace

example :
    Steps sequential_emit_first_machine 1
      sequential_first_initial sequential_first_final :=
  (firstNamespaceTrace_iff_steps
    sequential_emit_first_machine sequential_increment_second_machine
    0 0 (fun _ => 0) 1 sequential_first_initial sequential_first_final).1
    ((firstNamespaceTrace_iff_steps
      sequential_emit_first_machine sequential_increment_second_machine
      0 0 (fun _ => 0) 1 sequential_first_initial sequential_first_final).2
      sequential_first_trace)

example :
    Steps
      (composeMachine sequential_emit_first_machine
        sequential_increment_second_machine 0 0)
      1
      (embedSecondConfiguration sequential_transfer_stores.first
        sequential_second_initial)
      (embedSecondConfiguration sequential_transfer_stores.first
        sequential_second_final) :=
  (steps_second_fragment_iff
    sequential_emit_first_machine sequential_increment_second_machine
    0 0 sequential_transfer_stores.first 1
    sequential_second_initial sequential_second_final).1
    sequential_second_trace

example :
    Steps sequential_increment_second_machine 1
      sequential_second_initial sequential_second_final :=
  (steps_second_fragment_iff
    sequential_emit_first_machine sequential_increment_second_machine
    0 0 sequential_transfer_stores.first 1
    sequential_second_initial sequential_second_final).2
    (steps_second_fragment sequential_emit_first_machine
      sequential_increment_second_machine 0 0 sequential_transfer_stores.first
      sequential_second_trace)

example {fuel : Nat} {left right : Configuration Nat Nat}
    (hLeft : Steps sequential_increment_second_machine fuel
      sequential_second_initial left)
    (hRight : Steps sequential_increment_second_machine fuel
      sequential_second_initial right) :
    left = right :=
  Steps.deterministic hLeft hRight


example (firstCounters : Nat → Nat) (secondCounters : Nat → Nat)
    (output : Nat)
    (next : Configuration (Sum Nat Nat) (CompositionLabel Nat Nat))
    (hLinked :
      step
        (composeMachine sequential_emit_first_machine
          sequential_increment_second_machine 0 0)
        (linkedConfiguration (.transfer 0) firstCounters secondCounters output) =
          some next) :
    next = linkedConfiguration (.first 0) firstCounters
      (incrementStore secondCounters 0) output :=
  step_transfer_inv sequential_emit_first_machine
    sequential_increment_second_machine 0 0 0
    firstCounters secondCounters output next hLinked

example (firstCounters : Nat → Nat) (secondCounters : Nat → Nat)
    (output : Nat)
    (next : Configuration (Sum Nat Nat) (CompositionLabel Nat Nat))
    (hLinked :
      step
        (composeMachine sequential_emit_first_machine
          sequential_increment_second_machine 0 0)
        (linkedConfiguration (.first 1) firstCounters secondCounters output) =
          some next) :
    (firstCounters 0 = 0 ∧
      next = linkedConfiguration (.second 0) firstCounters secondCounters output) ∨
    (firstCounters 0 ≠ 0 ∧
      next = linkedConfiguration (.transfer 1)
        (decrementStore firstCounters 0) secondCounters output) :=
  step_first_halt_inv sequential_emit_first_machine
    sequential_increment_second_machine 0 0 1
    firstCounters secondCounters output next rfl hLinked


/-- Any terminal trace from the first halt to a terminal second start is the canonical transfer. -/
example (n fuel : Nat)
    (final : Configuration (Sum Nat Nat) (CompositionLabel Nat Nat))
    (trace :
      Steps
        (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
        fuel
        (linkedConfiguration (.first 0)
          (transferLoopStores n 5).first
          (transferLoopStores n 5).second
          7)
        final)
    (hFinalHalt :
      (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
        .instruction final.label = .halt) :
    fuel = 2 * n + 1 ∧
      final = linkedConfiguration (.second 0)
        (transferStores 0 0 n (transferLoopStores n 5)).first
        (transferStores 0 0 n (transferLoopStores n 5)).second
        7 :=
  transfer_loop_terminal_trace_unique
    transferLoopFirstMachine transferLoopSecondMachine 0 0 0 n fuel
    (transferLoopStores n 5) 7 final rfl rfl rfl trace hFinalHalt


/-! ## Full decomposition with a nonterminal second-component entry -/

def sequential_active_second_machine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .increment 1 0

def sequential_active_first_store : Nat → Nat :=
  decrementStore (decrementStore sequential_first_final.counters 0) 0

def sequential_active_second_store : Nat → Nat :=
  incrementStore (incrementStore (fun _ => 0) 0) 0

def sequential_active_second_final : Configuration Nat Nat where
  label := 0
  counters := sequential_active_second_store
  output := 1

/--
A complete phase decomposition for an active second start:
one first-component Emit, two complete transfer rounds, the zero exit,
and a zero-step active second suffix. The second machine has not halted.
-/
def sequential_active_decomposition :
    SequentialLinkedRun sequential_emit_first_machine
      sequential_active_second_machine 0 0
      6 sequential_first_initial (fun _ => 0)
      sequential_active_second_final sequential_active_first_store := by
  refine SequentialLinkedRun.firstStep ?_ ?_ ?_
  · simp [sequential_emit_first_machine, sequential_first_initial]
  · simp [step, sequential_emit_first_machine,
      sequential_first_initial, sequential_first_final]
  · refine SequentialLinkedRun.transferRound ?_ ?_ ?_
    · simp [sequential_emit_first_machine, sequential_first_final]
    · simp [sequential_first_final]
    · refine SequentialLinkedRun.transferRound ?_ ?_ ?_
      · simp [sequential_emit_first_machine, sequential_first_final]
      · simp [sequential_first_final, decrementStore]
      · refine SequentialLinkedRun.enterSecond ?_ ?_ (Steps.refl _)
        · simp [sequential_emit_first_machine, sequential_first_final,
            decrementStore, decrementStore]
        · simp [sequential_first_final, decrementStore, decrementStore]

/-- Every linked run with an active second entry is recovered by the reverse theorem. -/
example :
    SequentialLinkedRun sequential_emit_first_machine
      sequential_active_second_machine 0 0
      6 sequential_first_initial (fun _ => 0)
      sequential_active_second_final sequential_active_first_store := by
  have hLinked := SequentialLinkedRun.sound sequential_active_decomposition
  exact steps_compose_decompose
    sequential_emit_first_machine sequential_active_second_machine
    0 0 6 sequential_first_initial (fun _ => 0)
    sequential_active_first_store sequential_active_second_final hLinked

/-- The active second entry remains fuel-exhausted after the decomposed six-step prefix. -/
example :
    runFuel
      (composeMachine sequential_emit_first_machine
        sequential_active_second_machine 0 0)
      6
      (embedFirstConfiguration (fun _ => 0) sequential_first_initial) =
    .fuelExhausted
      (embedSecondConfiguration sequential_active_first_store
        sequential_active_second_final) := by
  have hLinked := SequentialLinkedRun.sound sequential_active_decomposition
  rw [runFuel_of_steps
    (composeMachine sequential_emit_first_machine sequential_active_second_machine 0 0)
    6
    (embedFirstConfiguration (fun _ => 0) sequential_first_initial)
    (embedSecondConfiguration sequential_active_first_store
      sequential_active_second_final)
    hLinked]
  simp [runFuel, composeMachine, sequential_active_second_machine,
    embedSecondConfiguration, linkedConfiguration]


/-- The active-entry decomposition contains exactly two complete transfer rounds. -/
example :
    sequential_active_decomposition.transferRoundCount = 2 := by
  exact sequential_active_decomposition.transferRoundCount_eq_firstHaltValue

/-- The value at the first halt boundary equals the two transfer rounds. -/
example :
    sequential_active_decomposition.firstHaltValue = 2 := by
  rfl

/-- Every complete decomposition has exhausted the designated first result register. -/
example :
    sequential_active_first_store 0 = 0 := by
  have hZero :=
    SequentialLinkedRun.final_result_zero sequential_active_decomposition
  simpa [sequential_active_first_store, sequential_first_final,
    transferStores, decrementStore] using hZero


/-- The active example performs one ordinary first-component transition. -/
example :
    sequential_active_decomposition.firstStepCount = 1 := rfl

/-- The active example has no completed ordinary second-component transition yet. -/
example :
    sequential_active_decomposition.secondStepCount = 0 := rfl

/-- The certificate's six transitions split into 1 + (2*2 + 1 + 0). -/
example :
    6 =
      sequential_active_decomposition.firstStepCount +
        (2 * sequential_active_decomposition.firstHaltValue + 1 +
          sequential_active_decomposition.secondStepCount) :=
  SequentialLinkedRun.fuel_decomposition_using_firstHaltValue
    sequential_active_decomposition


/-! ## Reverse decomposition of prefixes ending before SECOND entry -/

def sequential_active_partial_transfer_prefix :
    SequentialLinkedPrefix sequential_emit_first_machine
      sequential_active_second_machine 0 0
      2 sequential_first_initial (fun _ => 0)
      (linkedConfiguration (.transfer 1)
        (decrementStore sequential_first_final.counters 0)
        (fun _ => 0)
        1) := by
  refine SequentialLinkedPrefix.firstStep ?_ ?_ ?_
  · simp [sequential_emit_first_machine, sequential_first_initial]
  · simp [step, sequential_emit_first_machine,
      sequential_first_initial, sequential_first_final]
  · apply SequentialLinkedPrefix.stopTransfer
    · simp [sequential_emit_first_machine, sequential_first_final]
    · simp [sequential_first_final]

/-- A prefix ending midway through transfer is recovered from its exact linked trace. -/
example :
    SequentialLinkedPrefix sequential_emit_first_machine
      sequential_active_second_machine 0 0
      2 sequential_first_initial (fun _ => 0)
      (linkedConfiguration (.transfer 1)
        (decrementStore sequential_first_final.counters 0)
        (fun _ => 0)
        1) :=
  steps_compose_prefix_decompose
    sequential_emit_first_machine sequential_active_second_machine
    0 0 2 sequential_first_initial (fun _ => 0)
    (linkedConfiguration (.transfer 1)
      (decrementStore sequential_first_final.counters 0)
      (fun _ => 0)
      1)
    (SequentialLinkedPrefix.sound sequential_active_partial_transfer_prefix)

/-- A zero-step trace ending in FIRST is represented without fabricating a transition. -/
example :
    SequentialLinkedPrefix sequential_emit_first_machine
      sequential_active_second_machine 0 0
      0 sequential_first_initial (fun _ => 0)
      (embedFirstConfiguration (fun _ => 0) sequential_first_initial) :=
  steps_compose_prefix_decompose
    sequential_emit_first_machine sequential_active_second_machine
    0 0 0 sequential_first_initial (fun _ => 0)
    (embedFirstConfiguration (fun _ => 0) sequential_first_initial)
    (Steps.refl _)


/-- The same prefix grammar recovers the full trace ending at an active SECOND instruction. -/
example :
    SequentialLinkedPrefix sequential_emit_first_machine
      sequential_active_second_machine 0 0
      6 sequential_first_initial (fun _ => 0)
      (embedSecondConfiguration sequential_active_first_store
        sequential_active_second_final) :=
  steps_compose_prefix_decompose
    sequential_emit_first_machine sequential_active_second_machine
    0 0 6 sequential_first_initial (fun _ => 0)
    (embedSecondConfiguration sequential_active_first_store
      sequential_active_second_final)
    (SequentialLinkedRun.sound sequential_active_decomposition)

