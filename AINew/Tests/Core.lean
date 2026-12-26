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
