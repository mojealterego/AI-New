import AINew.Model.Decoder

open AINew.Model.Decoder

/-- Fixed-order greedy decoding keeps the first token on an exact tie. -/
example :
    greedyArgmax
      (fun token : Fin 3 => if token = 0 then (7 : ℚ) else 7)
      [0, 1, 2] 2 = 0 := by
  rfl

/-- An empty candidate list returns the explicit fallback token. -/
example :
    greedyArgmax (fun _ : Fin 3 => (0 : ℚ)) [] 2 = 2 := by
  rfl

/-- A later token replaces the current best only when its score is strictly larger. -/
example :
    greedyArgmax
      (fun token : Fin 3 => if token = 2 then (8 : ℚ) else 1)
      [0, 1, 2] 0 = 2 := by
  rfl
