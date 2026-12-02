import OMAStatements.S_mo_257399

open OMA.S_mo_257399

private theorem normalized_angle_le_half (a b : ℂ) : e a b ≤ 1 / 2 := by
  unfold e
  apply (div_le_iff₀ Real.two_pi_pos).2
  linarith [Complex.abs_arg_le_pi (b / a)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  apply ne_of_lt
  apply lt_of_le_of_lt (normalized_angle_le_half _ _)
  linarith [Real.two_le_pi]
