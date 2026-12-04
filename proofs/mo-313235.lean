import OMAStatements.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hlow hhigh
  have hL := Real.pi_pos.trans hlow
  constructor
  · exact sub_neg.mpr ((sq_lt_one_iff₀ (div_nonneg Real.pi_pos.le hL.le)).2
      ((div_lt_one₀ hL).2 hlow))
  · intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hratio : 1 ≤ (n : ℝ) * Real.pi / L :=
      (one_le_div₀ hL).2 (hhigh.le.trans (mul_le_mul_of_nonneg_right hn' Real.pi_pos.le))
    exact sub_nonneg.mpr (one_le_pow₀ hratio)
