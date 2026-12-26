import AINew.Model.LinearAttention
import AINew.Machine.Counter

open AINew.Model.LinearAttention
open AINew.Machine.Counter

/-- A two-coordinate exact dot product. -/
example :
    dotProduct (fun _ : Fin 2 => (1 : ℚ))
      (fun _ : Fin 2 => (2 : ℚ)) = 4 := by
  norm_num [dotProduct, Fin.sum_univ_succ]

/-- An additive write stores the exact outer product. -/
example :
    (linearWrite (emptyMemory (Key := Fin 2) (Value := Fin 1))
      (fun column => if column = 0 then (1 : ℚ) else 0)
      (fun _ => 3)).state 0 0 = 3 := by
  norm_num [linearWrite, emptyMemory]

/-- A counter machine can be defined without a hidden external runtime. -/
def oneStepIncrement : CounterMachine (Fin 1) (Fin 2) where
  start := 0
  instruction := fun _ => .increment 0 1

/-- The operational semantics increments the selected counter exactly once. -/
example :
    step oneStepIncrement
      { label := 0, counters := fun _ => 2, output := 0 } =
    some
      { label := 1
        counters := fun counter =>
          if counter = (0 : Fin 1) then 3 else 2
        output := 0 } := by
  rfl

/-- A halt at the current label is reported even when no fuel remains. -/
def immediatelyHalting : CounterMachine (Fin 1) (Fin 1) where
  start := 0
  instruction := fun _ => .halt

example :
    runFuel immediatelyHalting 0
      (initialConfiguration immediatelyHalting 0 5) =
    .halted (initialConfiguration immediatelyHalting 0 5) := by
  rfl

/-- Exhausting fuel preserves the current configuration and is not halt. -/
example :
    runFuel oneStepIncrement 0
      (initialConfiguration oneStepIncrement 0 5) =
    .fuelExhausted (initialConfiguration oneStepIncrement 0 5) := by
  rfl


/-- Delta-style zero/decrement takes the zero branch without changing counters. -/
def zeroDecrementMachine : CounterMachine (Fin 1) (Fin 3) where
  start := 0
  instruction := fun _ => .zeroOrDecrement 0 1 2

example :
    (step zeroDecrementMachine
      { label := 0, counters := fun _ => 0, output := 7 }).map
        (fun next => (next.label, next.counters 0, next.output)) =
      some (1, 0, 7) := by
  rfl

/-- A positive zero/decrement test takes the positive branch and decrements once. -/
example :
    (step zeroDecrementMachine
      { label := 0, counters := fun _ => 4, output := 7 }).map
        (fun next => (next.label, next.counters 0, next.output)) =
      some (2, 3, 7) := by
  rfl

/-- Emit increments only the output count. -/
def emitMachine : CounterMachine (Fin 1) (Fin 2) where
  start := 0
  instruction := fun _ => .emit 1

example :
    (step emitMachine
      { label := 0, counters := fun _ => 9, output := 4 }).map
        (fun next => (next.label, next.counters 0, next.output)) =
      some (1, 9, 5) := by
  rfl

/-- The theorem-level parallel/recurrent identity handles arbitrary finite histories. -/
example [Fintype (Fin 2)] :
    matrixVectorProduct
      (recurrentState
        [ (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0,
           fun _ : Fin 1 => 3) ])
      (fun i : Fin 2 => if i = 0 then (2 : ℚ) else 0) =
    parallelRead
      [ (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0,
         fun _ : Fin 1 => 3) ]
      (fun i : Fin 2 => if i = 0 then (2 : ℚ) else 0) := by
  exact parallel_eq_recurrent _ _


/-- The one-hot delta rule overwrites one slot and preserves every other slot. -/
example :
    deltaWrite 1 1
      (fun _ : Fin 1 => fun _ : Fin 2 => (5 : ℚ))
      (oneHotKey (0 : Fin 2))
      (fun _ : Fin 1 => (9 : ℚ)) =
    fun _ : Fin 1 => fun column : Fin 2 =>
      if column = 0 then 9 else 5 := by
  exact deltaWrite_oneHot_overwrite _ _ _


/-- Additive attention updates the normalizer by exactly key dot query. -/
example :
    normalizer
      (linearWrite (emptyMemory (Key := Fin 2) (Value := Fin 1))
        (fun i => if i = 0 then (1 : ℚ) else 0)
        (fun _ => 2))
      (fun i => if i = 0 then (3 : ℚ) else 0) = 3 := by
  norm_num [normalizer, linearWrite, emptyMemory, dotProduct, Fin.sum_univ_succ]

/-- Delta-rule overwrite test covers the selected and unselected columns. -/
example :
    deltaWrite 1 1
      (fun _ : Fin 1 => fun _ : Fin 2 => (5 : ℚ))
      (oneHotKey (0 : Fin 2))
      (fun _ : Fin 1 => (9 : ℚ)) 0 1 = 5 := by
  norm_num [deltaWrite, oneHotKey, Fin.sum_univ_succ]
