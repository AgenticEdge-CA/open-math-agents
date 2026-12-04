import OMAStatements.S_arxiv_2212_11461

open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11461.main := by
  intro d _
  let f (x : ℝ) := cos x * sin x ^ (d - 3)
  have hreflect := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
  have hodd (x : ℝ) : f (π - x) = -f x := by
    simp [f, cos_pi_sub, sin_pi_sub]
  simp only [hodd, intervalIntegral.integral_neg, sub_self, sub_zero] at hreflect
  have hzero : (∫ x in (0 : ℝ)..π, f x) = 0 := by linarith
  refine ⟨hzero, ?_⟩
  change (∫ x in (0 : ℝ)..π, f x * (1 - cos x)) < 0
  apply lt_of_lt_of_eq _ hzero
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_pos
  · dsimp [f]
    fun_prop
  · dsimp [f]
    fun_prop
  · intro x hx
    have hs := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2) (d - 3)
    dsimp [f]
    nlinarith [mul_nonneg (sq_nonneg (cos x)) hs]
  · obtain hp := pi_pos
    refine ⟨π / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hs := pow_pos (sin_pos_of_pos_of_lt_pi (by linarith : 0 < π / 4) (by linarith)) (d - 3)
    have hc : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    dsimp [f]
    nlinarith [mul_pos (mul_pos hc hc) hs]
