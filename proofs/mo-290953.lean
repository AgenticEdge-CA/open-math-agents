import OMAStatements.S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J inst r q α hα₀ hα₁ hr hq hr_sum hq_sum i
  constructor
  · intro j
    exact add_nonneg (mul_nonneg hα₀ (hr j))
      (mul_nonneg (sub_nonneg.mpr hα₁) (hq i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hr_sum, hq_sum i, mul_one, mul_one, add_sub_cancel]
