import OMAStatements.S_mo_261406

open OMA.S_mo_261406

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  have root_zero (k : ℤ) : root k 0 = 1 := rfl
  have root_one (k : ℤ) : root k 1 = 1 := rfl
  have root_two (k : ℤ) : root k 2 = k := rfl
  have root_three (k : ℤ) : root k 3 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    exact congrFun h (2 : Fin 4)
  · intro k
    simp only [pair, root_zero, root_one, root_two, root_three]
    ring
  · intro k x y
    simp only [pair, reflect, root_zero, root_one, root_two, root_three]
    ring
  · intro k x
    have h : pair (reflect k x) (root k) = -pair x (root k) := by
      simp only [pair, reflect, root_zero, root_one, root_two, root_three]
      ring
    funext i
    change x i - pair x (root k) * root k i -
      pair (reflect k x) (root k) * root k i = x i
    rw [h]
    ring
