import Mathlib
import AINew.Machine.CounterComposition

/-!
# Exact semantics of the sequential register-transfer loop

This module proves that the linker handoff terminates after exactly
2 * n + 1 transitions when the first fragment's result register contains n.
The result register is zero afterwards, the target register has been
increased by n, all other registers are unchanged, and the global output is
preserved.
-/

namespace AINew.Machine.CounterCompositionLoop

open AINew.Machine.Counter
open AINew.Machine.CounterComposition

universe u v w x

/-- Two disjoint stores used while transferring a value between fragments. -/
structure TransferStores
    (FirstCounter : Type w) (SecondCounter : Type x) where
  first : FirstCounter → Nat
  second : SecondCounter → Nat

/-- Decrement only the selected source register. -/
def decrementStore
    {Counter : Type w} [DecidableEq Counter]
    (store : Counter → Nat) (selected : Counter) : Counter → Nat :=
  fun counter => if counter = selected then store counter - 1 else store counter

/-- Increment only the selected destination register. -/
def incrementStore
    {Counter : Type w} [DecidableEq Counter]
    (store : Counter → Nat) (selected : Counter) : Counter → Nat :=
  fun counter => if counter = selected then store counter + 1 else store counter

/-- The stores after repeating the decrement/increment transfer cycle n times. -/
def transferStores
    {FirstCounter : Type w} {SecondCounter : Type x}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (firstResult : FirstCounter) (secondInput : SecondCounter) :
    Nat → TransferStores FirstCounter SecondCounter →
      TransferStores FirstCounter SecondCounter
  | 0, stores => stores
  | n + 1, stores =>
      transferStores firstResult secondInput n
        { first := decrementStore stores.first firstResult
          second := incrementStore stores.second secondInput }

/-- After n cycles, a source register that started at n is exactly zero. -/
theorem transferStores_first_zero
    {FirstCounter : Type w} {SecondCounter : Type x}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (firstResult : FirstCounter) (secondInput : SecondCounter)
    (n : Nat) (stores : TransferStores FirstCounter SecondCounter)
    (hSource : stores.first firstResult = n) :
    (transferStores firstResult secondInput n stores).first firstResult = 0 := by
  induction n generalizing stores with
  | zero =>
      simp [transferStores, hSource]
  | succ n ih =>
      have hPositive : stores.first firstResult ≠ 0 := by omega
      have hNext :
          (decrementStore stores.first firstResult) firstResult = n := by
        simp [decrementStore, hSource]
        omega
      simpa [transferStores] using
        ih
          { first := decrementStore stores.first firstResult
            second := incrementStore stores.second secondInput }
          hNext

/-- After n cycles, the destination register contains its old value plus n. -/
theorem transferStores_second_add
    {FirstCounter : Type w} {SecondCounter : Type x}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (firstResult : FirstCounter) (secondInput : SecondCounter)
    (n : Nat) (stores : TransferStores FirstCounter SecondCounter) :
    (transferStores firstResult secondInput n stores).second secondInput =
      stores.second secondInput + n := by
  induction n generalizing stores with
  | zero =>
      simp [transferStores]
  | succ n ih =>
      change
        (transferStores firstResult secondInput n
          { first := decrementStore stores.first firstResult
            second := incrementStore stores.second secondInput }).second secondInput =
          stores.second secondInput + (n + 1)
      rw [ih
        { first := decrementStore stores.first firstResult
          second := incrementStore stores.second secondInput }]
      simp [incrementStore]
      omega

/-- Exactly n single machine transitions, indexed by their source and target configurations. -/
inductive Steps
    {Counter : Type w} {Label : Type x}
    (machine : CounterMachine Counter Label) :
    Nat → Configuration Counter Label → Configuration Counter Label → Prop
  | refl (configuration : Configuration Counter Label) :
      Steps machine 0 configuration configuration
  | tail {fuel : Nat}
      {initial next final : Configuration Counter Label}
      (hStep : step machine initial = some next)
      (hRest : Steps machine fuel next final) :
      Steps machine (fuel + 1) initial final

/-- A run described by an exact transition trace reduces to the zero-fuel observation at its endpoint. -/
theorem runFuel_of_steps
    {Counter : Type w} {Label : Type x}
    [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel initial final,
      Steps machine fuel initial final →
      runFuel machine fuel initial = runFuel machine 0 final := by
  intro fuel
  induction fuel with
  | zero =>
      intro initial final hSteps
      cases hSteps
      rfl
  | succ fuel ih =>
      intro initial final hSteps
      cases hSteps with
      | tail hStep hRest =>
          simp [runFuel, hStep, ih _ _ hRest]

/--
The complete handoff trace takes exactly n decrement/transfer pairs plus
one final zero branch. The target store is updated additively and the output
field is unchanged.
-/
theorem transfer_loop_steps
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    Steps (composeMachine first second firstResult secondInput) (2 * n + 1)
      (linkedConfiguration (.first haltLabel) stores.first stores.second output)
      (linkedConfiguration (.second second.start)
        (transferStores firstResult secondInput n stores).first
        (transferStores firstResult secondInput n stores).second output) := by
  induction n generalizing stores with
  | zero =>
      have hZero : stores.first firstResult = 0 := hSource
      refine Steps.tail ?_ (Steps.refl _)
      simpa [hHalt, hZero] using
        (step_first_halt_zero first second firstResult secondInput haltLabel
          stores.first stores.second output hZero hHalt)
  | succ n ih =>
      have hPositive : stores.first firstResult ≠ 0 := by omega
      let afterDecrement : FirstCounter → Nat :=
        decrementStore stores.first firstResult
      let afterIncrement : SecondCounter → Nat :=
        incrementStore stores.second secondInput
      have hDecrement :
          afterDecrement firstResult = n := by
        simp [afterDecrement, decrementStore, hSource]
        omega
      have hFirstStep :
          step (composeMachine first second firstResult secondInput)
            (linkedConfiguration (.first haltLabel) stores.first stores.second output) =
              some (linkedConfiguration (.transfer haltLabel)
                afterDecrement stores.second output) := by
        simpa [afterDecrement, decrementStore] using
          (step_first_halt_positive first second firstResult secondInput haltLabel
            stores.first stores.second output hPositive hHalt)
      have hTransferStep :
          step (composeMachine first second firstResult secondInput)
            (linkedConfiguration (.transfer haltLabel) afterDecrement stores.second output) =
              some (linkedConfiguration (.first haltLabel) afterDecrement
                afterIncrement output) := by
        simpa [afterDecrement, afterIncrement, decrementStore, incrementStore] using
          (step_transfer first second firstResult secondInput haltLabel
            afterDecrement stores.second output)
      have hRest := ih
        { first := afterDecrement
          second := afterIncrement }
        hDecrement
      have hTrace :
          Steps (composeMachine first second firstResult secondInput)
            ((2 * n + 1) + 2)
            (linkedConfiguration (.first haltLabel) stores.first stores.second output)
            (linkedConfiguration (.second second.start)
              (transferStores firstResult secondInput (n + 1) stores).first
              (transferStores firstResult secondInput (n + 1) stores).second output) := by
        simpa [transferStores, afterDecrement, afterIncrement,
          Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Steps.tail hFirstStep (Steps.tail hTransferStep hRest))
      have hFuel : (2 * (n + 1) + 1) = ((2 * n + 1) + 2) := by omega
      simpa [hFuel] using hTrace

/--
After n complete decrement/transfer pairs, the machine is back at the
first halt site with the source register zero. This is exactly the state
one transition before the final zero-branch handoff.
-/
theorem transfer_loop_prefix_steps
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    Steps (composeMachine first second firstResult secondInput) (2 * n)
      (linkedConfiguration (.first haltLabel) stores.first stores.second output)
      (linkedConfiguration (.first haltLabel)
        (transferStores firstResult secondInput n stores).first
        (transferStores firstResult secondInput n stores).second output) := by
  induction n generalizing stores with
  | zero =>
      rfl
  | succ n ih =>
      have hPositive : stores.first firstResult ≠ 0 := by omega
      let afterDecrement : FirstCounter → Nat :=
        decrementStore stores.first firstResult
      let afterIncrement : SecondCounter → Nat :=
        incrementStore stores.second secondInput
      have hDecrement : afterDecrement firstResult = n := by
        simp [afterDecrement, decrementStore, hSource]
        omega
      have hFirstStep :
          step (composeMachine first second firstResult secondInput)
            (linkedConfiguration (.first haltLabel) stores.first stores.second output) =
              some (linkedConfiguration (.transfer haltLabel)
                afterDecrement stores.second output) := by
        simpa [afterDecrement, decrementStore] using
          (step_first_halt_positive first second firstResult secondInput haltLabel
            stores.first stores.second output hPositive hHalt)
      have hTransferStep :
          step (composeMachine first second firstResult secondInput)
            (linkedConfiguration (.transfer haltLabel) afterDecrement stores.second output) =
              some (linkedConfiguration (.first haltLabel) afterDecrement
                afterIncrement output) := by
        simpa [afterDecrement, afterIncrement, decrementStore, incrementStore] using
          (step_transfer first second firstResult secondInput haltLabel
            afterDecrement stores.second output)
      have hRest := ih
        { first := afterDecrement
          second := afterIncrement }
        hDecrement
      have hTrace :=
        Steps.tail hFirstStep (Steps.tail hTransferStep hRest)
      have hFuel : 2 * (n + 1) = (2 * n) + 2 := by omega
      simpa [hFuel, transferStores, afterDecrement, afterIncrement] using hTrace

/-- With one transition less than the complete handoff budget, the final zero branch has not run. -/
theorem runFuel_transfer_loop_one_short
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    runFuel (composeMachine first second firstResult secondInput) (2 * n)
      (linkedConfiguration (.first haltLabel) stores.first stores.second output) =
    .fuelExhausted (linkedConfiguration (.first haltLabel)
      (transferStores firstResult secondInput n stores).first
      (transferStores firstResult secondInput n stores).second output) := by
  have hTrace := transfer_loop_prefix_steps first second firstResult secondInput
    haltLabel n stores output hHalt hSource
  rw [runFuel_of_steps (composeMachine first second firstResult secondInput)
    (2 * n)
    (linkedConfiguration (.first haltLabel) stores.first stores.second output)
    (linkedConfiguration (.first haltLabel)
      (transferStores firstResult secondInput n stores).first
      (transferStores firstResult secondInput n stores).second output)
    hTrace]
  have hZero :=
    transferStores_first_zero firstResult secondInput n stores hSource
  simp [runFuel, composeMachine, hHalt]

/-- Running the exact handoff budget observes the second fragment's start state. -/
theorem runFuel_transfer_loop
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    runFuel (composeMachine first second firstResult secondInput) (2 * n + 1)
      (linkedConfiguration (.first haltLabel) stores.first stores.second output) =
    runFuel (composeMachine first second firstResult secondInput) 0
      (linkedConfiguration (.second second.start)
        (transferStores firstResult secondInput n stores).first
        (transferStores firstResult secondInput n stores).second output) := by
  apply runFuel_of_steps
  exact transfer_loop_steps first second firstResult secondInput haltLabel
    n stores output hHalt hSource

/--
The handoff consumes exactly 2*n+1 transitions. After that budget, the
bounded evaluator agrees with the zero-fuel observation at the second start:
it is halted exactly when the second fragment starts with halt.
-/
theorem runFuel_transfer_loop_status
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    runFuel (composeMachine first second firstResult secondInput) (2 * n + 1)
      (linkedConfiguration (.first haltLabel) stores.first stores.second output) =
      match second.instruction second.start with
      | .halt =>
          .halted (linkedConfiguration (.second second.start)
            (transferStores firstResult secondInput n stores).first
            (transferStores firstResult secondInput n stores).second output)
      | _ =>
          .fuelExhausted (linkedConfiguration (.second second.start)
            (transferStores firstResult secondInput n stores).first
            (transferStores firstResult secondInput n stores).second output) := by
  rw [runFuel_transfer_loop first second firstResult secondInput haltLabel
    n stores output hHalt hSource]
  cases hSecond : second.instruction second.start <;>
    simp [runFuel, composeMachine, hSecond]

/-- Non-source registers in the first fragment are preserved by every transfer cycle. -/
theorem transferStores_first_other
    {FirstCounter : Type w} {SecondCounter : Type x}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (firstResult : FirstCounter) (secondInput : SecondCounter)
    (n : Nat) (stores : TransferStores FirstCounter SecondCounter)
    (counter : FirstCounter) (hOther : counter ≠ firstResult) :
    (transferStores firstResult secondInput n stores).first counter =
      stores.first counter := by
  induction n generalizing stores with
  | zero =>
      rfl
  | succ n ih =>
      change
        (transferStores firstResult secondInput n
          { first := decrementStore stores.first firstResult
            second := incrementStore stores.second secondInput }).first counter =
          stores.first counter
      rw [ih
        { first := decrementStore stores.first firstResult
          second := incrementStore stores.second secondInput }]
      simp [decrementStore, hOther]

/-- Non-target registers in the second fragment are preserved by every transfer cycle. -/
theorem transferStores_second_other
    {FirstCounter : Type w} {SecondCounter : Type x}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (firstResult : FirstCounter) (secondInput : SecondCounter)
    (n : Nat) (stores : TransferStores FirstCounter SecondCounter)
    (counter : SecondCounter) (hOther : counter ≠ secondInput) :
    (transferStores firstResult secondInput n stores).second counter =
      stores.second counter := by
  induction n generalizing stores with
  | zero =>
      rfl
  | succ n ih =>
      change
        (transferStores firstResult secondInput n
          { first := decrementStore stores.first firstResult
            second := incrementStore stores.second secondInput }).second counter =
          stores.second counter
      rw [ih
        { first := decrementStore stores.first firstResult
          second := incrementStore stores.second secondInput }]
      simp [incrementStore, hOther]

/-- At the end of the exact handoff trace, the designated source register is zero. -/
theorem transfer_loop_source_zero
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    (transferStores firstResult secondInput n stores).first firstResult = 0 :=
  transferStores_first_zero firstResult secondInput n stores hSource

/-- At the end of the exact handoff trace, the destination contains its old value plus n. -/
theorem transfer_loop_target_add
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (hHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n) :
    (transferStores firstResult secondInput n stores).second secondInput =
      stores.second secondInput + n :=
  transferStores_second_add firstResult secondInput n stores


/-- Concatenate two exact transition traces that share an endpoint. -/
theorem Steps.append
    {Counter : Type w} {Label : Type x}
    {machine : CounterMachine Counter Label}
    {firstFuel secondFuel : Nat}
    {initial middle final : Configuration Counter Label}
    (firstTrace : Steps machine firstFuel initial middle)
    (secondTrace : Steps machine secondFuel middle final) :
    Steps machine (firstFuel + secondFuel) initial final := by
  induction firstTrace with
  | refl configuration =>
      simpa using secondTrace
  | @tail fuel start next endpoint hStep hRest ih =>
      have hRestTrace : Steps machine (fuel + secondFuel) next final :=
        ih secondTrace
      have hCombined := Steps.tail hStep hRestTrace
      have hLength : (fuel + secondFuel) + 1 = (fuel + 1) + secondFuel := by
        omega
      simpa [hLength] using hCombined

/-- Lift an exact first-fragment trace into the first namespace of a linked machine. -/
theorem steps_first_fragment
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (secondCounters : SecondCounter → Nat)
    {fuel : Nat}
    {initial final : Configuration FirstCounter FirstLabel}
    (trace : Steps first fuel initial final) :
    Steps (composeMachine first second firstResult secondInput) fuel
      (embedFirstConfiguration secondCounters initial)
      (embedFirstConfiguration secondCounters final) := by
  induction trace with
  | refl configuration =>
      exact Steps.refl _
  | @tail fuel initial next final hStep hRest ih =>
      have hNotHalt : first.instruction initial.label ≠ .halt := by
        intro hHalt
        rw [hHalt] at hStep
        simp [step] at hStep
      have hComm := step_first_fragment first second firstResult secondInput
        initial secondCounters hNotHalt
      have hLiftStep :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (embedFirstConfiguration secondCounters next) := by
        rw [hComm, hStep]
        rfl
      exact Steps.tail hLiftStep ih

/-- Lift an exact second-fragment trace into the second namespace of a linked machine. -/
theorem steps_second_fragment
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (firstCounters : FirstCounter → Nat)
    {fuel : Nat}
    {initial final : Configuration SecondCounter SecondLabel}
    (trace : Steps second fuel initial final) :
    Steps (composeMachine first second firstResult secondInput) fuel
      (embedSecondConfiguration firstCounters initial)
      (embedSecondConfiguration firstCounters final) := by
  induction trace with
  | refl configuration =>
      exact Steps.refl _
  | @tail fuel initial next final hStep hRest ih =>
      have hComm := step_second_fragment first second firstResult secondInput
        initial firstCounters
      have hLiftStep :
          step (composeMachine first second firstResult secondInput)
            (embedSecondConfiguration firstCounters initial) =
              some (embedSecondConfiguration firstCounters next) := by
        rw [hComm, hStep]
        rfl
      exact Steps.tail hLiftStep ih

/--
Sequential trace theorem for the linker.

The first component runs to a halt configuration whose result register is n.
The linker transfers n into the selected second input register, then runs the
second component from that exact post-transfer configuration. The resulting
linked trace is the concatenation of those three traces.
-/
theorem compose_steps_of_sequential_steps
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (n firstFuel secondFuel : Nat)
    (firstInitial firstFinal : Configuration FirstCounter FirstLabel)
    (hFirst : Steps first firstFuel firstInitial firstFinal)
    (hFirstHalt : first.instruction firstFinal.label = .halt)
    (hFirstResult : firstFinal.counters firstResult = n)
    (secondInitialCounters : SecondCounter → Nat)
    (secondInitial secondFinal : Configuration SecondCounter SecondLabel)
    (hSecondStart : secondInitial.label = second.start)
    (hSecondCounters :
      secondInitial.counters =
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).second)
    (hSecondOutput : secondInitial.output = firstFinal.output)
    (hSecond : Steps second secondFuel secondInitial secondFinal) :
    Steps (composeMachine first second firstResult secondInput)
      (firstFuel + ((2 * n + 1) + secondFuel))
      (embedFirstConfiguration secondInitialCounters firstInitial)
      (embedSecondConfiguration
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).first
        secondFinal) := by
  let stores : TransferStores FirstCounter SecondCounter :=
    { first := firstFinal.counters
      second := secondInitialCounters }
  have hFirstLift := steps_first_fragment first second firstResult secondInput
    secondInitialCounters hFirst
  have hHandoff := transfer_loop_steps first second firstResult secondInput
    firstFinal.label n stores firstFinal.output hFirstHalt hFirstResult
  have hHandoffLift :
      Steps (composeMachine first second firstResult secondInput) (2 * n + 1)
        (embedFirstConfiguration secondInitialCounters firstFinal)
        (embedSecondConfiguration
          (transferStores firstResult secondInput n stores).first
          secondInitial) := by
    simpa [stores, embedFirstConfiguration, embedSecondConfiguration,
      linkedConfiguration, hSecondStart, hSecondCounters, hSecondOutput] using hHandoff
  have hSecondLift := steps_second_fragment first second firstResult secondInput
    (transferStores firstResult secondInput n stores).first hSecond
  have hAll := Steps.append hFirstLift (Steps.append hHandoffLift hSecondLift)
  simpa [stores, Nat.add_assoc] using hAll

/-- The linked machine's exact bounded run agrees with the final state of the sequential component traces. -/
theorem runFuel_compose_of_sequential_steps
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (n firstFuel secondFuel : Nat)
    (firstInitial firstFinal : Configuration FirstCounter FirstLabel)
    (hFirst : Steps first firstFuel firstInitial firstFinal)
    (hFirstHalt : first.instruction firstFinal.label = .halt)
    (hFirstResult : firstFinal.counters firstResult = n)
    (secondInitialCounters : SecondCounter → Nat)
    (secondInitial secondFinal : Configuration SecondCounter SecondLabel)
    (hSecondStart : secondInitial.label = second.start)
    (hSecondCounters :
      secondInitial.counters =
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).second)
    (hSecondOutput : secondInitial.output = firstFinal.output)
    (hSecond : Steps second secondFuel secondInitial secondFinal) :
    runFuel (composeMachine first second firstResult secondInput)
      (firstFuel + ((2 * n + 1) + secondFuel))
      (embedFirstConfiguration secondInitialCounters firstInitial) =
    runFuel (composeMachine first second firstResult secondInput) 0
      (embedSecondConfiguration
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).first
        secondFinal) := by
  apply runFuel_of_steps
  exact compose_steps_of_sequential_steps first second firstResult secondInput
    n firstFuel secondFuel firstInitial firstFinal hFirst hFirstHalt
    hFirstResult secondInitialCounters secondInitial secondFinal hSecondStart
    hSecondCounters hSecondOutput hSecond

/-- A sequentially composed run is reported halted when the second trace ends at halt. -/
theorem runFuel_compose_halted
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (n firstFuel secondFuel : Nat)
    (firstInitial firstFinal : Configuration FirstCounter FirstLabel)
    (hFirst : Steps first firstFuel firstInitial firstFinal)
    (hFirstHalt : first.instruction firstFinal.label = .halt)
    (hFirstResult : firstFinal.counters firstResult = n)
    (secondInitialCounters : SecondCounter → Nat)
    (secondInitial secondFinal : Configuration SecondCounter SecondLabel)
    (hSecondStart : secondInitial.label = second.start)
    (hSecondCounters :
      secondInitial.counters =
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).second)
    (hSecondOutput : secondInitial.output = firstFinal.output)
    (hSecond : Steps second secondFuel secondInitial secondFinal)
    (hSecondHalt : second.instruction secondFinal.label = .halt) :
    runFuel (composeMachine first second firstResult secondInput)
      (firstFuel + ((2 * n + 1) + secondFuel))
      (embedFirstConfiguration secondInitialCounters firstInitial) =
    .halted (embedSecondConfiguration
      (transferStores firstResult secondInput n
        { first := firstFinal.counters
          second := secondInitialCounters }).first secondFinal) := by
  rw [runFuel_compose_of_sequential_steps first second firstResult secondInput
    n firstFuel secondFuel firstInitial firstFinal hFirst hFirstHalt
    hFirstResult secondInitialCounters secondInitial secondFinal hSecondStart
    hSecondCounters hSecondOutput hSecond]
  simp [runFuel, composeMachine, hSecondHalt]



/--
If both component traces are finite and the second component ends at halt,
the resulting value belongs to the unbounded partial output of the linked
machine. This transports the exact bounded composition theorem through the
existing runFuel/StateTransition.eval equivalence.
-/
theorem runUntilHalt_compose_mem
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (n firstFuel secondFuel : Nat)
    (firstInitial firstFinal : Configuration FirstCounter FirstLabel)
    (hFirst : Steps first firstFuel firstInitial firstFinal)
    (hFirstHalt : first.instruction firstFinal.label = .halt)
    (hFirstResult : firstFinal.counters firstResult = n)
    (secondInitialCounters : SecondCounter → Nat)
    (secondInitial secondFinal : Configuration SecondCounter SecondLabel)
    (hSecondStart : secondInitial.label = second.start)
    (hSecondCounters :
      secondInitial.counters =
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).second)
    (hSecondOutput : secondInitial.output = firstFinal.output)
    (hSecond : Steps second secondFuel secondInitial secondFinal)
    (hSecondHalt : second.instruction secondFinal.label = .halt) :
    secondFinal.output ∈
      runUntilHalt (composeMachine first second firstResult secondInput)
        (embedFirstConfiguration secondInitialCounters firstInitial) := by
  apply (runUntilHalt_mem_iff_runFuel_halted
    (composeMachine first second firstResult secondInput)
    (embedFirstConfiguration secondInitialCounters firstInitial)
    secondFinal.output).2
  exact ⟨firstFuel + ((2 * n + 1) + secondFuel),
    embedSecondConfiguration
      (transferStores firstResult secondInput n
        { first := firstFinal.counters
          second := secondInitialCounters }).first secondFinal,
    runFuel_compose_halted first second firstResult secondInput
      n firstFuel secondFuel firstInitial firstFinal hFirst hFirstHalt
      hFirstResult secondInitialCounters secondInitial secondFinal hSecondStart
      hSecondCounters hSecondOutput hSecond hSecondHalt,
    rfl⟩

/-- A sequentially composed run is fuel-exhausted when the second trace ends at a non-halt instruction. -/
theorem runFuel_compose_exhausted
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (n firstFuel secondFuel : Nat)
    (firstInitial firstFinal : Configuration FirstCounter FirstLabel)
    (hFirst : Steps first firstFuel firstInitial firstFinal)
    (hFirstHalt : first.instruction firstFinal.label = .halt)
    (hFirstResult : firstFinal.counters firstResult = n)
    (secondInitialCounters : SecondCounter → Nat)
    (secondInitial secondFinal : Configuration SecondCounter SecondLabel)
    (hSecondStart : secondInitial.label = second.start)
    (hSecondCounters :
      secondInitial.counters =
        (transferStores firstResult secondInput n
          { first := firstFinal.counters
            second := secondInitialCounters }).second)
    (hSecondOutput : secondInitial.output = firstFinal.output)
    (hSecond : Steps second secondFuel secondInitial secondFinal)
    (hSecondNotHalt : second.instruction secondFinal.label ≠ .halt) :
    runFuel (composeMachine first second firstResult secondInput)
      (firstFuel + ((2 * n + 1) + secondFuel))
      (embedFirstConfiguration secondInitialCounters firstInitial) =
    .fuelExhausted (embedSecondConfiguration
      (transferStores firstResult secondInput n
        { first := firstFinal.counters
          second := secondInitialCounters }).first secondFinal) := by
  rw [runFuel_compose_of_sequential_steps first second firstResult secondInput
    n firstFuel secondFuel firstInitial firstFinal hFirst hFirstHalt
    hFirstResult secondInitialCounters secondInitial secondFinal hSecondStart
    hSecondCounters hSecondOutput hSecond]
  cases hInstruction : second.instruction secondFinal.label with
  | halt =>
      exact False.elim (hSecondNotHalt hInstruction)
  | increment counter next =>
      simp [runFuel, composeMachine, embedSecondConfiguration,
        linkedConfiguration, hInstruction]
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      simp [runFuel, composeMachine, embedSecondConfiguration,
        linkedConfiguration, hInstruction]
  | emit next =>
      simp [runFuel, composeMachine, embedSecondConfiguration,
        linkedConfiguration, hInstruction]



/-- A trace constrained to remain in the first component's label namespace. -/
inductive FirstNamespaceTrace
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (secondCounters : SecondCounter → Nat) :
    Nat → Configuration FirstCounter FirstLabel →
      Configuration FirstCounter FirstLabel → Prop
  | refl (configuration : Configuration FirstCounter FirstLabel) :
      FirstNamespaceTrace first second firstResult secondInput secondCounters
        0 configuration configuration
  | tail {fuel : Nat}
      {initial next final : Configuration FirstCounter FirstLabel}
      (hStep :
        step (composeMachine first second firstResult secondInput)
          (embedFirstConfiguration secondCounters initial) =
            some (embedFirstConfiguration secondCounters next))
      (hRest :
        FirstNamespaceTrace first second firstResult secondInput secondCounters
          fuel next final) :
      FirstNamespaceTrace first second firstResult secondInput secondCounters
        (fuel + 1) initial final

/-- A one-step transition that remains in the first namespace must be an original first-machine step. -/
theorem step_first_fragment_inv
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (configuration next : Configuration FirstCounter FirstLabel)
    (secondCounters : SecondCounter → Nat)
    (hNotHalt : first.instruction configuration.label ≠ .halt)
    (hLinked :
      step (composeMachine first second firstResult secondInput)
        (embedFirstConfiguration secondCounters configuration) =
          some (embedFirstConfiguration secondCounters next)) :
    step first configuration = some next := by
  rw [step_first_fragment first second firstResult secondInput
    configuration secondCounters hNotHalt] at hLinked
  cases hOriginal : step first configuration with
  | none =>
      simp [hOriginal] at hLinked
  | some originalNext =>
      have hEmbedded :
          embedFirstConfiguration secondCounters originalNext =
            embedFirstConfiguration secondCounters next := by
        simpa [hOriginal] using hLinked
      have hSame : originalNext = next := by
        apply Configuration.ext
        · simpa [embedFirstConfiguration, linkedConfiguration] using
            congrArg Configuration.label hEmbedded
        · funext counter
          have hCounter := congrArg
            (fun state : Configuration (Sum FirstCounter SecondCounter)
              (CompositionLabel FirstLabel SecondLabel) =>
                state.counters (.inl counter)) hEmbedded
          simpa [embedFirstConfiguration, linkedConfiguration] using hCounter
        · simpa [embedFirstConfiguration, linkedConfiguration] using
            congrArg Configuration.output hEmbedded
      simpa [hSame] using hOriginal

/-- Inverting a transfer-controller step recovers its unique updated second store. -/
theorem step_transfer_inv
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (returnLabel : FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat)
    (next : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel))
    (hLinked :
      step (composeMachine first second firstResult secondInput)
        (linkedConfiguration (.transfer returnLabel)
          firstCounters secondCounters output) = some next) :
    next = linkedConfiguration (.first returnLabel) firstCounters
      (incrementStore secondCounters secondInput) output := by
  have hStep := step_transfer first second firstResult secondInput
    returnLabel firstCounters secondCounters output
  rw [hStep] at hLinked
  exact (Option.some.inj hLinked).symm

/-- Inverting a first-fragment halt transition identifies zero-exit versus transfer. -/
theorem step_first_halt_inv
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat)
    (next : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel))
    (hHalt : first.instruction haltLabel = .halt)
    (hLinked :
      step (composeMachine first second firstResult secondInput)
        (linkedConfiguration (.first haltLabel)
          firstCounters secondCounters output) = some next) :
    (firstCounters firstResult = 0 ∧
      next = linkedConfiguration (.second second.start)
        firstCounters secondCounters output) ∨
    (firstCounters firstResult ≠ 0 ∧
      next = linkedConfiguration (.transfer haltLabel)
        (decrementStore firstCounters firstResult) secondCounters output) := by
  by_cases hZero : firstCounters firstResult = 0
  · left
    constructor
    · exact hZero
    · have hStep := step_first_halt_zero first second firstResult secondInput
        haltLabel firstCounters secondCounters output hZero hHalt
      rw [hStep] at hLinked
      exact (Option.some.inj hLinked).symm
  · right
    constructor
    · exact hZero
    · have hStep := step_first_halt_positive first second firstResult secondInput
        haltLabel firstCounters secondCounters output hZero hHalt
      rw [hStep] at hLinked
      have hEqual := (Option.some.inj hLinked).symm
      simpa [decrementStore] using hEqual

/-- Reverse simulation for a trace that stays entirely in the first namespace. -/
theorem firstNamespaceTrace_iff_steps
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (secondCounters : SecondCounter → Nat)
    (fuel : Nat)
    (initial final : Configuration FirstCounter FirstLabel) :
    FirstNamespaceTrace first second firstResult secondInput secondCounters
      fuel initial final ↔ Steps first fuel initial final := by
  constructor
  · intro trace
    induction trace with
    | refl configuration =>
        exact Steps.refl _
    | @tail fuel initial next final hStep hRest ih =>
        have hNotHalt : first.instruction initial.label ≠ .halt := by
          intro hHalt
          rw [hHalt] at hStep
          simp [step, composeMachine, embedFirstConfiguration,
            linkedConfiguration] at hStep
        have hOriginal := step_first_fragment_inv first second
          firstResult secondInput initial next secondCounters hNotHalt hStep
        exact Steps.tail hOriginal ih
  · intro trace
    induction trace with
    | refl configuration =>
        exact FirstNamespaceTrace.refl _ _ _ _ _ configuration
    | @tail fuel initial next final hStep hRest ih =>
        have hNotHalt : first.instruction initial.label ≠ .halt := by
          intro hHalt
          rw [hHalt] at hStep
          simp [step] at hStep
        have hComm := step_first_fragment first second firstResult secondInput
          initial secondCounters hNotHalt
        have hLinked :
            step (composeMachine first second firstResult secondInput)
              (embedFirstConfiguration secondCounters initial) =
                some (embedFirstConfiguration secondCounters next) := by
          rw [hComm, hStep]
          rfl
        exact FirstNamespaceTrace.tail hLinked ih

/-- A one-step transition in the second namespace has a unique original second-machine predecessor. -/
theorem step_second_fragment_inv
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (configuration : Configuration SecondCounter SecondLabel)
    (firstCounters : FirstCounter → Nat)
    (next : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel))
    (hLinked :
      step (composeMachine first second firstResult secondInput)
        (embedSecondConfiguration firstCounters configuration) = some next) :
    ∃ nextOriginal,
      step second configuration = some nextOriginal ∧
        embedSecondConfiguration firstCounters nextOriginal = next := by
  rw [step_second_fragment first second firstResult secondInput
    configuration firstCounters] at hLinked
  cases hOriginal : step second configuration with
  | none =>
      simp [hOriginal] at hLinked
  | some nextOriginal =>
      have hEmbedded :
          embedSecondConfiguration firstCounters nextOriginal = next := by
        simpa [hOriginal] using hLinked
      exact ⟨nextOriginal, hOriginal, hEmbedded⟩

/-- Reverse simulation for all finite traces that stay in the second namespace. -/
theorem steps_second_fragment_iff
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (firstCounters : FirstCounter → Nat)
    (fuel : Nat)
    (initial final : Configuration SecondCounter SecondLabel) :
    Steps second fuel initial final ↔
      Steps (composeMachine first second firstResult secondInput) fuel
        (embedSecondConfiguration firstCounters initial)
        (embedSecondConfiguration firstCounters final) := by
  constructor
  · exact steps_second_fragment first second firstResult secondInput
      firstCounters
  · intro trace
    induction trace with
    | refl configuration =>
        exact Steps.refl _
    | @tail fuel initial next final hStep hRest ih =>
        obtain ⟨nextOriginal, hOriginal, hEmbedded⟩ :=
          step_second_fragment_inv first second firstResult secondInput
            initial firstCounters (embedSecondConfiguration firstCounters next) hStep
        have hSame : nextOriginal = next := by
          apply Configuration.ext
          · simpa [embedSecondConfiguration, linkedConfiguration] using
              congrArg Configuration.label hEmbedded
          · funext counter
            have hCounter := congrArg
              (fun state : Configuration (Sum FirstCounter SecondCounter)
                (CompositionLabel FirstLabel SecondLabel) =>
                  state.counters (.inr counter)) hEmbedded
            simpa [embedSecondConfiguration, linkedConfiguration] using hCounter
          · simpa [embedSecondConfiguration, linkedConfiguration] using
              congrArg Configuration.output hEmbedded
        subst nextOriginal
        exact Steps.tail hOriginal ih

/-- Determinism of exact-length traces for deterministic counter machines. -/
theorem Steps.deterministic
    {Counter : Type w} {Label : Type x}
    [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {fuel : Nat}
    {initial left right : Configuration Counter Label}
    (hLeft : Steps machine fuel initial left)
    (hRight : Steps machine fuel initial right) :
    left = right := by
  induction hLeft with
  | refl configuration =>
      cases hRight
      rfl
  | @tail fuel initial next final hStep hRest ih =>
      cases hRight with
      | tail hStepRight hRestRight =>
          have hNext := step_deterministic machine initial hStep hStepRight
          cases hNext
          exact ih hRestRight




/-- Two finite traces of a deterministic machine cannot end at different halted states. -/
theorem Steps.final_unique
    {Counter : Type w} {Label : Type x}
    [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {fuelLeft fuelRight : Nat}
    {initial leftFinal rightFinal : Configuration Counter Label}
    (hLeft : Steps machine fuelLeft initial leftFinal)
    (hRight : Steps machine fuelRight initial rightFinal)
    (hLeftHalt : machine.instruction leftFinal.label = .halt)
    (hRightHalt : machine.instruction rightFinal.label = .halt) :
    leftFinal = rightFinal := by
  induction hLeft generalizing fuelRight rightFinal with
  | refl configuration =>
      cases hRight with
      | refl =>
          rfl
      | @tail fuel initial next final hStep hRest =>
          have hNone : step machine configuration = none :=
            (step_eq_none_iff_halt machine configuration).2 hLeftHalt
          rw [hNone] at hStep
          contradiction
  | @tail fuel initial next final hStep hRest ih =>
      cases hRight with
      | refl configuration =>
          have hNone : step machine initial = none :=
            (step_eq_none_iff_halt machine initial).2 hRightHalt
          rw [hNone] at hStep
          contradiction
      | @tail fuelRight initialRight nextRight finalRight hStepRight hRestRight =>
          have hNext := step_deterministic machine initial hStep hStepRight
          cases hNext
          exact ih hRestRight hLeftHalt hRightHalt

/-- Two finite traces to the same halted state have the same exact length. -/
theorem Steps.length_unique_of_halted_final
    {Counter : Type w} {Label : Type x}
    [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {fuelLeft fuelRight : Nat}
    {initial final : Configuration Counter Label}
    (hLeft : Steps machine fuelLeft initial final)
    (hRight : Steps machine fuelRight initial final)
    (hFinalHalt : machine.instruction final.label = .halt) :
    fuelLeft = fuelRight := by
  induction hLeft generalizing fuelRight with
  | refl configuration =>
      cases hRight with
      | refl =>
          rfl
      | @tail fuel initial next final hStep hRest =>
          have hNone : step machine configuration = none :=
            (step_eq_none_iff_halt machine configuration).2 hFinalHalt
          rw [hNone] at hStep
          contradiction
  | @tail fuel initial next final hStep hRest ih =>
      cases hRight with
      | refl configuration =>
          have hNone : step machine initial = none :=
            (step_eq_none_iff_halt machine initial).2 hFinalHalt
          rw [hNone] at hStep
          contradiction
      | @tail fuelRight initialRight nextRight finalRight hStepRight hRestRight =>
          have hNext := step_deterministic machine initial hStep hStepRight
          cases hNext
          have hRestLength := ih hRestRight hFinalHalt
          omega

/--
Reverse characterization of the transfer loop when the second machine's
entry instruction is terminal. Any finite linked trace from the first halt
to a terminal state must be the canonical 2*n+1 handoff trace.
-/
theorem transfer_loop_terminal_trace_unique
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (n fuel : Nat)
    (stores : TransferStores FirstCounter SecondCounter)
    (output : Nat)
    (final : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel))
    (hFirstHalt : first.instruction haltLabel = .halt)
    (hSource : stores.first firstResult = n)
    (hSecondStartHalt : second.instruction second.start = .halt)
    (hTrace : Steps (composeMachine first second firstResult secondInput) fuel
      (linkedConfiguration (.first haltLabel) stores.first stores.second output)
      final)
    (hFinalHalt :
      (composeMachine first second firstResult secondInput).instruction final.label = .halt) :
    fuel = 2 * n + 1 ∧
      final = linkedConfiguration (.second second.start)
        (transferStores firstResult secondInput n stores).first
        (transferStores firstResult secondInput n stores).second output := by
  have hCanonical := transfer_loop_steps first second firstResult secondInput
    haltLabel n stores output hFirstHalt hSource
  have hCanonicalHalt :
      (composeMachine first second firstResult secondInput).instruction
        (.second second.start) = .halt := by
    simp [composeMachine, hSecondStartHalt]
  have hFinalEqual :=
    Steps.final_unique hTrace hCanonical hFinalHalt hCanonicalHalt
  have hCanonicalAtFinal :
      Steps (composeMachine first second firstResult secondInput) (2 * n + 1)
        (linkedConfiguration (.first haltLabel) stores.first stores.second output)
        final := by
    simpa [hFinalEqual] using hCanonical
  exact ⟨Steps.length_unique_of_halted_final hTrace hCanonicalAtFinal hFinalHalt,
    hFinalEqual⟩




/-- A zero-length exact trace has identical endpoints. -/
theorem Steps.zero_endpoints_eq
    {Counter : Type w} {Label : Type x}
    {machine : CounterMachine Counter Label}
    {initial final : Configuration Counter Label}
    (trace : Steps machine 0 initial final) :
    initial = final := by
  cases trace
  rfl

/--
A syntax-directed data certificate for a complete finite transition path
from the first component into the second component. Ordinary first-fragment
steps are kept separate from complete decrement/increment transfer rounds.
The zero branch enters the second component and carries its remaining finite
trace, including the case where the second component is still active.
The certificate lives in Type because its constructors are inspected to
compute transfer-round counts and the value observed at the first halt.
-/
inductive SequentialLinkedRun
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter) :
    Nat →
      Configuration FirstCounter FirstLabel →
      (SecondCounter → Nat) →
      Configuration SecondCounter SecondLabel →
      (FirstCounter → Nat) → Type (max u (max v (max w x)))
  | firstStep
      {fuel : Nat}
      {initial next : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      {secondFinal : Configuration SecondCounter SecondLabel}
      {finalFirstCounters : FirstCounter → Nat}
      (hNotHalt : first.instruction initial.label ≠ .halt)
      (hStep : step first initial = some next)
      (hRest : SequentialLinkedRun first second firstResult secondInput
        fuel next secondCounters secondFinal finalFirstCounters) :
      SequentialLinkedRun first second firstResult secondInput
        (fuel + 1) initial secondCounters secondFinal finalFirstCounters
  | transferRound
      {fuel : Nat}
      {initial : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      {secondFinal : Configuration SecondCounter SecondLabel}
      {finalFirstCounters : FirstCounter → Nat}
      (hHalt : first.instruction initial.label = .halt)
      (hPositive : initial.counters firstResult ≠ 0)
      (hRest : SequentialLinkedRun first second firstResult secondInput
        fuel
        { initial with
          counters := decrementStore initial.counters firstResult }
        (incrementStore secondCounters secondInput)
        secondFinal finalFirstCounters) :
      SequentialLinkedRun first second firstResult secondInput
        (fuel + 2) initial secondCounters secondFinal finalFirstCounters
  | enterSecond
      {fuel : Nat}
      {initial : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      {secondFinal : Configuration SecondCounter SecondLabel}
      (hHalt : first.instruction initial.label = .halt)
      (hZero : initial.counters firstResult = 0)
      (hSecond : Steps second fuel
        { label := second.start
          counters := secondCounters
          output := initial.output }
        secondFinal) :
      SequentialLinkedRun first second firstResult secondInput
        (fuel + 1) initial secondCounters secondFinal initial.counters

/-- A first-namespace embedding and a second-namespace embedding cannot be equal. -/
theorem embedFirst_ne_embedSecond
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    (secondCounters : SecondCounter → Nat)
    (firstConfiguration : Configuration FirstCounter FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondConfiguration : Configuration SecondCounter SecondLabel) :
    embedFirstConfiguration secondCounters firstConfiguration ≠
      embedSecondConfiguration firstCounters secondConfiguration := by
  intro hEqual
  have hLabel := congrArg Configuration.label hEqual
  simp [embedFirstConfiguration, embedSecondConfiguration,
    linkedConfiguration] at hLabel

/-- A transfer-controller configuration is disjoint from every second-namespace configuration. -/
theorem transfer_ne_embedSecond
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    (returnLabel : FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat)
    (firstCountersFinal : FirstCounter → Nat)
    (secondFinal : Configuration SecondCounter SecondLabel) :
    linkedConfiguration (.transfer returnLabel)
        firstCounters secondCounters output ≠
      embedSecondConfiguration firstCountersFinal secondFinal := by
  intro hEqual
  have hLabel := congrArg Configuration.label hEqual
  simp [embedSecondConfiguration, linkedConfiguration] at hLabel

/-- Once a trace is in the second namespace, the first counter store never changes. -/
theorem steps_second_preserves_first
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (firstCounters : FirstCounter → Nat) :
    ∀ fuel (initial : Configuration SecondCounter SecondLabel)
      (final : Configuration (Sum FirstCounter SecondCounter)
        (CompositionLabel FirstLabel SecondLabel)),
      Steps (composeMachine first second firstResult secondInput)
        fuel (embedSecondConfiguration firstCounters initial) final →
      ∀ counter : FirstCounter,
        final.counters (.inl counter) = firstCounters counter := by
  intro fuel
  induction fuel with
  | zero =>
      intro initial final trace counter
      have hEqual := Steps.zero_endpoints_eq trace
      rw [hEqual]
      rfl
  | succ fuel ih =>
      intro initial final trace counter
      cases trace with
      | tail hStep hRest =>
          obtain ⟨nextOriginal, hOriginal, hEmbedded⟩ :=
            step_second_fragment_inv first second firstResult secondInput
              initial firstCounters _ hStep
          have hRest' :
              Steps (composeMachine first second firstResult secondInput)
                fuel (embedSecondConfiguration firstCounters nextOriginal) final := by
            rw [hEmbedded]
            exact hRest
          exact ih nextOriginal final hRest' counter

/-- Every syntax-directed sequential decomposition produces a linked-machine trace. -/
theorem SequentialLinkedRun.sound
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) :
    Steps (composeMachine first second firstResult secondInput) fuel
      (embedFirstConfiguration secondCounters initial)
      (embedSecondConfiguration finalFirstCounters secondFinal) := by
  induction trace with
  | firstStep hNotHalt hStep hRest ih =>
      have hLinked :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (embedFirstConfiguration secondCounters next) := by
        rw [step_first_fragment first second firstResult secondInput
          initial secondCounters hNotHalt]
        simp [hStep]
      exact Steps.tail hLinked ih
  | transferRound hHalt hPositive hRest ih =>
      let afterFirst : FirstCounter → Nat :=
        decrementStore initial.counters firstResult
      let afterSecond : SecondCounter → Nat :=
        incrementStore secondCounters secondInput
      have hFirst :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (linkedConfiguration (.transfer initial.label)
                afterFirst secondCounters initial.output) := by
        simpa [afterFirst, decrementStore, embedFirstConfiguration,
          linkedConfiguration] using
          (step_first_halt_positive first second firstResult secondInput
            initial.label initial.counters secondCounters initial.output
            hPositive hHalt)
      have hTransfer :
          step (composeMachine first second firstResult secondInput)
            (linkedConfiguration (.transfer initial.label)
              afterFirst secondCounters initial.output) =
              some (embedFirstConfiguration afterSecond
                { initial with counters := afterFirst }) := by
        simpa [afterFirst, afterSecond, decrementStore, incrementStore,
          embedFirstConfiguration, linkedConfiguration] using
          (step_transfer first second firstResult secondInput initial.label
            afterFirst secondCounters initial.output)
      have hRestTrace := ih
      have hCombined := Steps.tail hFirst (Steps.tail hTransfer hRestTrace)
      simpa [afterFirst, afterSecond, Nat.add_assoc] using hCombined
  | enterSecond hHalt hZero hSecond =>
      have hEnter :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (embedSecondConfiguration initial.counters
                { label := second.start
                  counters := secondCounters
                  output := initial.output }) := by
        simpa [embedFirstConfiguration, embedSecondConfiguration,
          linkedConfiguration] using
          (step_first_halt_zero first second firstResult secondInput
            initial.label initial.counters secondCounters initial.output
            hZero hHalt)
      have hSecondLift := steps_second_fragment first second firstResult secondInput
        initial.counters hSecond
      simpa [embedFirstConfiguration, embedSecondConfiguration,
        linkedConfiguration] using Steps.tail hEnter hSecondLift




/--
Complete reverse decomposition for a finite linked trace that starts in the
first namespace and ends in the second namespace.

The resulting witness separates every ordinary first-component transition,
every full transfer round, the unique zero-exit boundary, and the remaining
second-component trace. The theorem covers an active second start as well as
a terminal one.
-/
/-- Count the complete two-transition transfer rounds in a decomposition certificate. -/
def SequentialLinkedRun.transferRoundCount
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) : Nat :=
  match trace with
  | .firstStep _ _ rest => rest.transferRoundCount
  | .transferRound _ _ rest => rest.transferRoundCount + 1
  | .enterSecond _ _ _ => 0

/-- Value of the result register when the first halt boundary is reached. -/
def SequentialLinkedRun.firstHaltValue
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) : Nat :=
  match trace with
  | .firstStep _ _ rest => rest.firstHaltValue
  | .transferRound _ _ _ => initial.counters firstResult
  | .enterSecond _ _ _ => 0

/-- Number of ordinary transitions executed by the first component. -/
def SequentialLinkedRun.firstStepCount
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) : Nat :=
  match trace with
  | .firstStep _ _ rest => rest.firstStepCount + 1
  | .transferRound _ _ rest => rest.firstStepCount
  | .enterSecond _ _ _ => 0

/-- Number of transitions executed by the second component after the zero-exit boundary. -/
def SequentialLinkedRun.secondStepCount
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) : Nat :=
  match trace with
  | .firstStep _ _ rest => rest.secondStepCount
  | .transferRound _ _ rest => rest.secondStepCount
  | .enterSecond _ _ _ => fuel - 1

/-- The certificate's fuel equals the exact sum of its first, transfer and second stages. -/
theorem SequentialLinkedRun.fuel_decomposition
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) :
    fuel =
      trace.firstStepCount +
        (2 * trace.transferRoundCount + 1 + trace.secondStepCount) := by
  induction trace with
  | firstStep hNotHalt hStep hRest ih =>
      simp only [SequentialLinkedRun.firstStepCount,
        SequentialLinkedRun.transferRoundCount,
        SequentialLinkedRun.secondStepCount] at *
      omega
  | transferRound hHalt hPositive hRest ih =>
      simp only [SequentialLinkedRun.firstStepCount,
        SequentialLinkedRun.transferRoundCount,
        SequentialLinkedRun.secondStepCount] at *
      omega
  | enterSecond hHalt hZero hSecond =>
      simp [SequentialLinkedRun.firstStepCount,
        SequentialLinkedRun.transferRoundCount,
        SequentialLinkedRun.secondStepCount] <;> omega

/-- The exact trace length exposes the result value transferred at the first halt boundary. -/
theorem SequentialLinkedRun.fuel_decomposition_using_firstHaltValue
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) :
    fuel =
      trace.firstStepCount +
        (2 * trace.firstHaltValue + 1 + trace.secondStepCount) := by
  rw [← SequentialLinkedRun.transferRoundCount_eq_firstHaltValue trace]
  exact SequentialLinkedRun.fuel_decomposition trace

/-- Every complete sequential decomposition ends with the first result register exhausted. -/
theorem SequentialLinkedRun.final_result_zero
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) :
    finalFirstCounters firstResult = 0 := by
  induction trace with
  | firstStep hNotHalt hStep hRest ih =>
      exact ih
  | transferRound hHalt hPositive hRest ih =>
      exact ih
  | enterSecond hHalt hZero hSecond =>
      exact hZero

/-- The number of transfer rounds equals the value at the first halt boundary. -/
theorem SequentialLinkedRun.transferRoundCount_eq_firstHaltValue
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {secondFinal : Configuration SecondCounter SecondLabel}
    {finalFirstCounters : FirstCounter → Nat}
    (trace : SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters secondFinal finalFirstCounters) :
    trace.transferRoundCount = trace.firstHaltValue := by
  induction trace with
  | firstStep hNotHalt hStep hRest ih =>
      simpa [SequentialLinkedRun.transferRoundCount,
        SequentialLinkedRun.firstHaltValue] using ih
  | transferRound hHalt hPositive hRest ih =>
      have hRestValue :
          hRest.firstHaltValue =
            (decrementStore initial.counters firstResult) firstResult := by
        cases hRest with
        | firstStep hRestNotHalt hRestStep hRestRest =>
            exact False.elim (hRestNotHalt hHalt)
        | transferRound hRestHalt hRestPositive hRestRest =>
            rfl
        | enterSecond hRestHalt hRestZero hRestSteps =>
            simp [SequentialLinkedRun.firstHaltValue, decrementStore,
              hRestZero]
            omega
      simp only [SequentialLinkedRun.transferRoundCount,
        SequentialLinkedRun.firstHaltValue]
      rw [ih, hRestValue]
      simp [decrementStore]
      omega
  | enterSecond hHalt hZero hSecond =>
      simp [SequentialLinkedRun.transferRoundCount,
        SequentialLinkedRun.firstHaltValue, hZero]

theorem steps_compose_decompose
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (fuel : Nat)
    (initial : Configuration FirstCounter FirstLabel)
    (secondCounters : SecondCounter → Nat)
    (finalFirstCounters : FirstCounter → Nat)
    (finalSecond : Configuration SecondCounter SecondLabel)
    (hTrace : Steps (composeMachine first second firstResult secondInput) fuel
      (embedFirstConfiguration secondCounters initial)
      (embedSecondConfiguration finalFirstCounters finalSecond)) :
    SequentialLinkedRun first second firstResult secondInput
      fuel initial secondCounters finalSecond finalFirstCounters := by
  revert hTrace
  induction fuel using Nat.strong_induction_on
      generalizing initial secondCounters finalFirstCounters finalSecond with
  | h fuel ih =>
      intro hTrace
      by_cases hFuelZero : fuel = 0
      · subst fuel
        have hEqual := Steps.zero_endpoints_eq hTrace
        exact False.elim
          (embedFirst_ne_embedSecond secondCounters initial
            finalFirstCounters finalSecond hEqual)
      · cases fuel with
        | zero =>
            exact False.elim (hFuelZero rfl)
        | succ predecessor =>
          cases hTrace with
          | tail tailFuel start next final hStep hRest =>
            have hInstructionEq : start = embedFirstConfiguration secondCounters initial := rfl
            subst start
            cases hInstruction : first.instruction initial.label with
            | increment counter nextLabel =>
              have hNotHalt : first.instruction initial.label ≠ .halt := by
                simp [hInstruction]
              have hComm := step_first_fragment first second firstResult secondInput
                initial secondCounters hNotHalt
              rw [hComm] at hStep
              cases hOriginal : step first initial with
              | none =>
                  simp [hOriginal] at hStep
              | some nextOriginal =>
                  have hNextEq :
                      embedFirstConfiguration secondCounters nextOriginal = next := by
                    simpa [hOriginal] using hStep
                  have hRest' :
                      Steps (composeMachine first second firstResult secondInput)
                        tailFuel
                        (embedFirstConfiguration secondCounters nextOriginal)
                        (embedSecondConfiguration finalFirstCounters finalSecond) := by
                    rw [← hNextEq]
                    exact hRest
                  have hLess : tailFuel < fuel := by omega
                  exact SequentialLinkedRun.firstStep hNotHalt hOriginal
                    (ih tailFuel hLess initial nextOriginal secondCounters
                      finalFirstCounters finalSecond hRest')
            | zeroOrDecrement counter zeroBranch positiveBranch =>
              have hNotHalt : first.instruction initial.label ≠ .halt := by
                simp [hInstruction]
              have hComm := step_first_fragment first second firstResult secondInput
                initial secondCounters hNotHalt
              rw [hComm] at hStep
              cases hOriginal : step first initial with
              | none =>
                  simp [hOriginal] at hStep
              | some nextOriginal =>
                  have hNextEq :
                      embedFirstConfiguration secondCounters nextOriginal = next := by
                    simpa [hOriginal] using hStep
                  have hRest' :
                      Steps (composeMachine first second firstResult secondInput)
                        tailFuel
                        (embedFirstConfiguration secondCounters nextOriginal)
                        (embedSecondConfiguration finalFirstCounters finalSecond) := by
                    rw [← hNextEq]
                    exact hRest
                  have hLess : tailFuel < fuel := by omega
                  exact SequentialLinkedRun.firstStep hNotHalt hOriginal
                    (ih tailFuel hLess initial nextOriginal secondCounters
                      finalFirstCounters finalSecond hRest')
            | emit nextLabel =>
              have hNotHalt : first.instruction initial.label ≠ .halt := by
                simp [hInstruction]
              have hComm := step_first_fragment first second firstResult secondInput
                initial secondCounters hNotHalt
              rw [hComm] at hStep
              cases hOriginal : step first initial with
              | none =>
                  simp [hOriginal] at hStep
              | some nextOriginal =>
                  have hNextEq :
                      embedFirstConfiguration secondCounters nextOriginal = next := by
                    simpa [hOriginal] using hStep
                  have hRest' :
                      Steps (composeMachine first second firstResult secondInput)
                        tailFuel
                        (embedFirstConfiguration secondCounters nextOriginal)
                        (embedSecondConfiguration finalFirstCounters finalSecond) := by
                    rw [← hNextEq]
                    exact hRest
                  have hLess : tailFuel < fuel := by omega
                  exact SequentialLinkedRun.firstStep hNotHalt hOriginal
                    (ih tailFuel hLess initial nextOriginal secondCounters
                      finalFirstCounters finalSecond hRest')
            | halt =>
              by_cases hZero : initial.counters firstResult = 0
              · have hEnter :
                    step (composeMachine first second firstResult secondInput)
                      (embedFirstConfiguration secondCounters initial) =
                    some (embedSecondConfiguration initial.counters
                      { label := second.start
                        counters := secondCounters
                        output := initial.output }) := by
                    simpa [embedFirstConfiguration, embedSecondConfiguration,
                      linkedConfiguration] using
                      (step_first_halt_zero first second firstResult secondInput
                        initial.label initial.counters secondCounters initial.output
                        hZero hInstruction)
                rw [hEnter] at hStep
                have hBoundaryEq :
                    embedSecondConfiguration initial.counters
                      ({ label := second.start
                         counters := secondCounters
                         output := initial.output } : Configuration SecondCounter SecondLabel) =
                    next := Option.some.inj hStep
                have hRest' :
                    Steps (composeMachine first second firstResult secondInput)
                      tailFuel
                      (embedSecondConfiguration initial.counters
                        { label := second.start
                          counters := secondCounters
                          output := initial.output })
                      (embedSecondConfiguration finalFirstCounters finalSecond) := by
                  rw [← hBoundaryEq]
                  exact hRest
                have hPres := steps_second_preserves_first first second
                  firstResult secondInput initial.counters tailFuel
                  ({ label := second.start
                     counters := secondCounters
                     output := initial.output } : Configuration SecondCounter SecondLabel)
                  (embedSecondConfiguration finalFirstCounters finalSecond)
                  hRest'
                have hFinalFirst : finalFirstCounters = initial.counters := by
                  funext counter
                  have hCounter := hPres counter
                  simpa [embedSecondConfiguration, linkedConfiguration] using hCounter
                rw [hFinalFirst] at hRest'
                have hSecond :
                    Steps second tailFuel
                      { label := second.start
                        counters := secondCounters
                        output := initial.output }
                      finalSecond :=
                  (steps_second_fragment_iff first second firstResult secondInput
                    initial.counters tailFuel
                    { label := second.start
                      counters := secondCounters
                      output := initial.output }
                    finalSecond).2 hRest'
                exact SequentialLinkedRun.enterSecond hInstruction hZero hSecond
              · let firstAfter : Configuration FirstCounter FirstLabel :=
                  { initial with
                    counters := decrementStore initial.counters firstResult }
                let transferState :=
                  linkedConfiguration (.transfer initial.label)
                    firstAfter.counters secondCounters initial.output
                have hTransferStart :
                    step (composeMachine first second firstResult secondInput)
                      (embedFirstConfiguration secondCounters initial) =
                      some transferState := by
                  simpa [firstAfter, transferState, decrementStore,
                    embedFirstConfiguration, linkedConfiguration] using
                    (step_first_halt_positive first second firstResult secondInput
                      initial.label initial.counters secondCounters initial.output
                      hZero hInstruction)
                rw [hTransferStart] at hStep
                have hTransferStartEq : transferState = next := Option.some.inj hStep
                have hRestAtTransfer :
                    Steps (composeMachine first second firstResult secondInput)
                      tailFuel transferState
                      (embedSecondConfiguration finalFirstCounters finalSecond) := by
                  rw [← hTransferStartEq]
                  exact hRest
                by_cases hTailZero : tailFuel = 0
                · subst tailFuel
                  have hEqual := Steps.zero_endpoints_eq hRestAtTransfer
                  exact False.elim
                    (transfer_ne_embedSecond initial.label firstAfter.counters
                      secondCounters initial.output finalFirstCounters finalSecond hEqual)
                · cases tailFuel with
                  | zero =>
                      exact False.elim (hTailZero rfl)
                  | succ innerFuel =>
                    cases hRestAtTransfer with
                    | tail hTransferStep hRestAfterTransfer =>
                        let secondAfter := incrementStore secondCounters secondInput
                        have hTransferExpected :
                            step (composeMachine first second firstResult secondInput)
                              transferState =
                              some (embedFirstConfiguration secondAfter firstAfter) := by
                          simpa [transferState, secondAfter, embedFirstConfiguration,
                            linkedConfiguration] using
                            (step_transfer first second firstResult secondInput
                              initial.label firstAfter.counters secondCounters initial.output)
                        rw [hTransferExpected] at hTransferStep
                        have hReturnEq :
                            embedFirstConfiguration secondAfter firstAfter = next := by
                          exact Option.some.inj hTransferStep
                        have hRestAfterTransfer' :
                            Steps (composeMachine first second firstResult secondInput)
                              innerFuel
                              (embedFirstConfiguration secondAfter firstAfter)
                              (embedSecondConfiguration finalFirstCounters finalSecond) := by
                          rw [← hReturnEq]
                          exact hRestAfterTransfer
                        have hLess : innerFuel < fuel := by omega
                        have hRecursive := ih innerFuel hLess firstAfter secondAfter
                          finalFirstCounters finalSecond hRestAfterTransfer'
                        have hFuel : innerFuel + 2 = fuel := by omega
                        simpa [hFuel] using
                          (SequentialLinkedRun.transferRound hInstruction hZero hRecursive)




/--
A phase-complete certificate for every finite linked prefix beginning in the
first namespace. It can stop in FIRST, after the first half of a transfer
round in TRANSFER, or at any state in SECOND.
-/
inductive SequentialLinkedPrefix
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter) :
    Nat →
      Configuration FirstCounter FirstLabel →
      (SecondCounter → Nat) →
      Configuration (Sum FirstCounter SecondCounter)
        (CompositionLabel FirstLabel SecondLabel) →
      Type (max u (max v (max w x)))
  | stopFirst
      (initial : Configuration FirstCounter FirstLabel)
      (secondCounters : SecondCounter → Nat) :
      SequentialLinkedPrefix first second firstResult secondInput
        0 initial secondCounters
        (embedFirstConfiguration secondCounters initial)
  | firstStep
      {fuel : Nat}
      {initial next : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      {final : Configuration (Sum FirstCounter SecondCounter)
        (CompositionLabel FirstLabel SecondLabel)}
      (hNotHalt : first.instruction initial.label ≠ .halt)
      (hStep : step first initial = some next)
      (hRest : SequentialLinkedPrefix first second firstResult secondInput
        fuel next secondCounters final) :
      SequentialLinkedPrefix first second firstResult secondInput
        (fuel + 1) initial secondCounters final
  | stopTransfer
      {initial : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      (hHalt : first.instruction initial.label = .halt)
      (hPositive : initial.counters firstResult ≠ 0) :
      SequentialLinkedPrefix first second firstResult secondInput
        1 initial secondCounters
        (linkedConfiguration (.transfer initial.label)
          (decrementStore initial.counters firstResult)
          secondCounters initial.output)
  | transferRound
      {fuel : Nat}
      {initial : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      {final : Configuration (Sum FirstCounter SecondCounter)
        (CompositionLabel FirstLabel SecondLabel)}
      (hHalt : first.instruction initial.label = .halt)
      (hPositive : initial.counters firstResult ≠ 0)
      (hRest : SequentialLinkedPrefix first second firstResult secondInput
        fuel
        { initial with counters := decrementStore initial.counters firstResult }
        (incrementStore secondCounters secondInput)
        final) :
      SequentialLinkedPrefix first second firstResult secondInput
        (fuel + 2) initial secondCounters final
  | enterSecond
      {fuel : Nat}
      {initial : Configuration FirstCounter FirstLabel}
      {secondCounters : SecondCounter → Nat}
      {secondFinal : Configuration SecondCounter SecondLabel}
      (hHalt : first.instruction initial.label = .halt)
      (hZero : initial.counters firstResult = 0)
      (hSecond : Steps second fuel
        { label := second.start
          counters := secondCounters
          output := initial.output }
        secondFinal) :
      SequentialLinkedPrefix first second firstResult secondInput
        (fuel + 1) initial secondCounters
        (embedSecondConfiguration initial.counters secondFinal)

/-- A phase-complete prefix certificate produces the corresponding exact linked trace. -/
theorem SequentialLinkedPrefix.sound
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    {first : CounterMachine FirstCounter FirstLabel}
    {second : CounterMachine SecondCounter SecondLabel}
    {firstResult : FirstCounter}
    {secondInput : SecondCounter}
    {fuel : Nat}
    {initial : Configuration FirstCounter FirstLabel}
    {secondCounters : SecondCounter → Nat}
    {final : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel)}
    (trace : SequentialLinkedPrefix first second firstResult secondInput
      fuel initial secondCounters final) :
    Steps (composeMachine first second firstResult secondInput) fuel
      (embedFirstConfiguration secondCounters initial) final := by
  induction trace with
  | stopFirst initial secondCounters =>
      exact Steps.refl _
  | firstStep hNotHalt hStep hRest ih =>
      have hLinked :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (embedFirstConfiguration secondCounters next) := by
        rw [step_first_fragment first second firstResult secondInput
          initial secondCounters hNotHalt]
        simp [hStep]
      exact Steps.tail hLinked ih
  | stopTransfer hHalt hPositive =>
      have hLinked :=
        step_first_halt_positive first second firstResult secondInput
          initial.label initial.counters secondCounters initial.output
          hPositive hHalt
      simpa [embedFirstConfiguration, linkedConfiguration, decrementStore] using
        (Steps.tail hLinked (Steps.refl _))
  | transferRound hHalt hPositive hRest ih =>
      let afterFirst : FirstCounter → Nat :=
        decrementStore initial.counters firstResult
      let afterSecond : SecondCounter → Nat :=
        incrementStore secondCounters secondInput
      have hFirst :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (linkedConfiguration (.transfer initial.label)
                afterFirst secondCounters initial.output) := by
        simpa [afterFirst, decrementStore, embedFirstConfiguration,
          linkedConfiguration] using
          (step_first_halt_positive first second firstResult secondInput
            initial.label initial.counters secondCounters initial.output
            hPositive hHalt)
      have hTransfer :
          step (composeMachine first second firstResult secondInput)
            (linkedConfiguration (.transfer initial.label)
              afterFirst secondCounters initial.output) =
              some (embedFirstConfiguration afterSecond
                { initial with counters := afterFirst }) := by
        simpa [afterFirst, afterSecond, decrementStore, incrementStore,
          embedFirstConfiguration, linkedConfiguration] using
          (step_transfer first second firstResult secondInput initial.label
            afterFirst secondCounters initial.output)
      have hCombined := Steps.tail hFirst (Steps.tail hTransfer ih)
      simpa [afterFirst, afterSecond, Nat.add_assoc] using hCombined
  | enterSecond hHalt hZero hSecond =>
      have hEnter :
          step (composeMachine first second firstResult secondInput)
            (embedFirstConfiguration secondCounters initial) =
              some (embedSecondConfiguration initial.counters
                { label := second.start
                  counters := secondCounters
                  output := initial.output }) := by
        simpa [embedFirstConfiguration, embedSecondConfiguration,
          linkedConfiguration] using
          (step_first_halt_zero first second firstResult secondInput
            initial.label initial.counters secondCounters initial.output
            hZero hHalt)
      have hSecondLift := steps_second_fragment first second firstResult secondInput
        initial.counters hSecond
      simpa [embedFirstConfiguration, embedSecondConfiguration,
        linkedConfiguration] using Steps.tail hEnter hSecondLift

/-- Decompose any linked suffix that starts in SECOND into a source-machine trace. -/
theorem steps_from_second_decompose
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (firstCounters : FirstCounter → Nat)
    (fuel : Nat)
    (initial : Configuration SecondCounter SecondLabel)
    (final : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel))
    (trace : Steps (composeMachine first second firstResult secondInput)
      fuel (embedSecondConfiguration firstCounters initial) final) :
    ∃ finalSecond,
      final = embedSecondConfiguration firstCounters finalSecond ∧
        Steps second fuel initial finalSecond := by
  revert trace
  induction fuel generalizing initial final with
  | zero =>
      intro initial final trace
      have hEqual := Steps.zero_endpoints_eq trace
      exact ⟨initial, hEqual.symm, Steps.refl _⟩
  | succ fuel ih =>
      intro initial final trace
      cases trace with
      | tail hStep hRest =>
          obtain ⟨nextOriginal, hOriginal, hEmbedded⟩ :=
            step_second_fragment_inv first second firstResult secondInput
              initial firstCounters _ hStep
          have hRest' :
              Steps (composeMachine first second firstResult secondInput)
                fuel (embedSecondConfiguration firstCounters nextOriginal) final := by
            rw [← hEmbedded]
            exact hRest
          obtain ⟨finalSecond, hFinal, hSecondRest⟩ :=
            ih nextOriginal final hRest'
          exact ⟨finalSecond, hFinal, Steps.tail hOriginal hSecondRest⟩

/--
Completeness for every finite prefix, independently of its endpoint phase.
The recovered certificate may end in FIRST, TRANSFER, or SECOND.
-/
theorem steps_compose_prefix_decompose
    {FirstCounter : Type w} {SecondCounter : Type x}
    {FirstLabel : Type u} {SecondLabel : Type v}
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (fuel : Nat)
    (initial : Configuration FirstCounter FirstLabel)
    (secondCounters : SecondCounter → Nat)
    (final : Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel))
    (hTrace : Steps (composeMachine first second firstResult secondInput) fuel
      (embedFirstConfiguration secondCounters initial) final) :
    SequentialLinkedPrefix first second firstResult secondInput
      fuel initial secondCounters final := by
  revert hTrace
  induction fuel using Nat.strong_induction_on
      generalizing initial secondCounters final with
  | h fuel ih =>
      intro hTrace
      by_cases hFuelZero : fuel = 0
      · subst fuel
        have hEqual := Steps.zero_endpoints_eq hTrace
        rw [← hEqual]
        exact SequentialLinkedPrefix.stopFirst initial secondCounters
      · cases fuel with
        | zero =>
            exact False.elim (hFuelZero rfl)
        | succ predecessor =>
            cases hTrace with
            | tail tailFuel start next endpoint hStep hRest =>
                have hStart : start = embedFirstConfiguration secondCounters initial := rfl
                subst start
                cases hInstruction : first.instruction initial.label with
                | increment counter nextLabel =>
                    have hNotHalt : first.instruction initial.label ≠ .halt := by
                      simp [hInstruction]
                    have hComm := step_first_fragment first second firstResult secondInput
                      initial secondCounters hNotHalt
                    rw [hComm] at hStep
                    cases hOriginal : step first initial with
                    | none =>
                        simp [hOriginal] at hStep
                    | some nextOriginal =>
                        have hNextEq :
                            embedFirstConfiguration secondCounters nextOriginal = next := by
                          simpa [hOriginal] using hStep
                        have hRest' :
                            Steps (composeMachine first second firstResult secondInput)
                              tailFuel
                              (embedFirstConfiguration secondCounters nextOriginal)
                              endpoint := by
                          rw [← hNextEq]
                          exact hRest
                        have hLess : tailFuel < fuel := by omega
                        exact SequentialLinkedPrefix.firstStep hNotHalt hOriginal
                          (ih tailFuel hLess initial nextOriginal secondCounters endpoint hRest')
                | zeroOrDecrement counter zeroBranch positiveBranch =>
                    have hNotHalt : first.instruction initial.label ≠ .halt := by
                      simp [hInstruction]
                    have hComm := step_first_fragment first second firstResult secondInput
                      initial secondCounters hNotHalt
                    rw [hComm] at hStep
                    cases hOriginal : step first initial with
                    | none =>
                        simp [hOriginal] at hStep
                    | some nextOriginal =>
                        have hNextEq :
                            embedFirstConfiguration secondCounters nextOriginal = next := by
                          simpa [hOriginal] using hStep
                        have hRest' :
                            Steps (composeMachine first second firstResult secondInput)
                              tailFuel
                              (embedFirstConfiguration secondCounters nextOriginal)
                              endpoint := by
                          rw [← hNextEq]
                          exact hRest
                        have hLess : tailFuel < fuel := by omega
                        exact SequentialLinkedPrefix.firstStep hNotHalt hOriginal
                          (ih tailFuel hLess initial nextOriginal secondCounters endpoint hRest')
                | emit nextLabel =>
                    have hNotHalt : first.instruction initial.label ≠ .halt := by
                      simp [hInstruction]
                    have hComm := step_first_fragment first second firstResult secondInput
                      initial secondCounters hNotHalt
                    rw [hComm] at hStep
                    cases hOriginal : step first initial with
                    | none =>
                        simp [hOriginal] at hStep
                    | some nextOriginal =>
                        have hNextEq :
                            embedFirstConfiguration secondCounters nextOriginal = next := by
                          simpa [hOriginal] using hStep
                        have hRest' :
                            Steps (composeMachine first second firstResult secondInput)
                              tailFuel
                              (embedFirstConfiguration secondCounters nextOriginal)
                              endpoint := by
                          rw [← hNextEq]
                          exact hRest
                        have hLess : tailFuel < fuel := by omega
                        exact SequentialLinkedPrefix.firstStep hNotHalt hOriginal
                          (ih tailFuel hLess initial nextOriginal secondCounters endpoint hRest')
                | halt =>
                    by_cases hZero : initial.counters firstResult = 0
                    · have hEnter :
                          step (composeMachine first second firstResult secondInput)
                            (embedFirstConfiguration secondCounters initial) =
                              some (embedSecondConfiguration initial.counters
                                { label := second.start
                                  counters := secondCounters
                                  output := initial.output }) := by
                          simpa [embedFirstConfiguration, embedSecondConfiguration,
                            linkedConfiguration] using
                            (step_first_halt_zero first second firstResult secondInput
                              initial.label initial.counters secondCounters initial.output
                              hZero hInstruction)
                      rw [hEnter] at hStep
                      have hBoundaryEq :
                          embedSecondConfiguration initial.counters
                            ({ label := second.start
                               counters := secondCounters
                               output := initial.output } :
                                Configuration SecondCounter SecondLabel) = next :=
                        Option.some.inj hStep
                      have hRest' :
                          Steps (composeMachine first second firstResult secondInput)
                            tailFuel
                            (embedSecondConfiguration initial.counters
                              { label := second.start
                                counters := secondCounters
                                output := initial.output })
                            endpoint := by
                        rw [← hBoundaryEq]
                        exact hRest
                      obtain ⟨finalSecond, hFinal, hSecond⟩ :=
                        steps_from_second_decompose first second firstResult secondInput
                          initial.counters tailFuel
                          { label := second.start
                            counters := secondCounters
                            output := initial.output }
                          endpoint hRest'
                      rw [hFinal]
                      exact SequentialLinkedPrefix.enterSecond hInstruction hZero hSecond
                    · have hTransferStart :
                          step (composeMachine first second firstResult secondInput)
                            (embedFirstConfiguration secondCounters initial) =
                              some (linkedConfiguration (.transfer initial.label)
                                (decrementStore initial.counters firstResult)
                                secondCounters initial.output) := by
                          simpa [embedFirstConfiguration, linkedConfiguration,
                            decrementStore] using
                            (step_first_halt_positive first second firstResult secondInput
                              initial.label initial.counters secondCounters initial.output
                              hZero hInstruction)
                      rw [hTransferStart] at hStep
                      have hTransferState :
                          linkedConfiguration (.transfer initial.label)
                            (decrementStore initial.counters firstResult)
                            secondCounters initial.output = next :=
                        Option.some.inj hStep
                      have hRestAtTransfer :
                          Steps (composeMachine first second firstResult secondInput)
                            tailFuel
                            (linkedConfiguration (.transfer initial.label)
                              (decrementStore initial.counters firstResult)
                              secondCounters initial.output)
                            endpoint := by
                        rw [← hTransferState]
                        exact hRest
                      by_cases hTailZero : tailFuel = 0
                      · subst tailFuel
                        have hEqual := Steps.zero_endpoints_eq hRestAtTransfer
                        rw [← hEqual]
                        exact SequentialLinkedPrefix.stopTransfer hInstruction hZero
                      · cases tailFuel with
                        | zero =>
                            exact False.elim (hTailZero rfl)
                        | succ innerFuel =>
                            cases hRestAtTransfer with
                            | tail hTransferStep hRestAfterTransfer =>
                                let afterFirst :=
                                  decrementStore initial.counters firstResult
                                let afterSecond :=
                                  incrementStore secondCounters secondInput
                                have hTransferExpected :
                                    step (composeMachine first second firstResult secondInput)
                                      (linkedConfiguration (.transfer initial.label)
                                        afterFirst secondCounters initial.output) =
                                      some (embedFirstConfiguration afterSecond
                                        { initial with counters := afterFirst }) := by
                                  simpa [afterFirst, afterSecond, embedFirstConfiguration,
                                    linkedConfiguration] using
                                    (step_transfer first second firstResult secondInput
                                      initial.label afterFirst secondCounters initial.output)
                                rw [hTransferExpected] at hTransferStep
                                have hReturnEq :
                                    embedFirstConfiguration afterSecond
                                      { initial with counters := afterFirst } = next :=
                                  Option.some.inj hTransferStep
                                have hRestAfterTransfer' :
                                    Steps (composeMachine first second firstResult secondInput)
                                      innerFuel
                                      (embedFirstConfiguration afterSecond
                                        { initial with counters := afterFirst })
                                      endpoint := by
                                  rw [← hReturnEq]
                                  exact hRestAfterTransfer
                                have hLess : innerFuel < fuel := by omega
                                have hRecursive := ih innerFuel hLess
                                  { initial with counters := afterFirst }
                                  afterSecond endpoint hRestAfterTransfer'
                                have hFuel : innerFuel + 2 = fuel := by omega
                                simpa [hFuel] using
                                  (SequentialLinkedPrefix.transferRound
                                    hInstruction hZero hRecursive)


end AINew.Machine.CounterCompositionLoop
