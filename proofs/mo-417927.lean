import OMAStatements.S_mo_417927

-- Credit: @AgenticEdge-CA

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB _ hmax hg hlap hpde x
  refine (hmax x).trans (le_of_not_gt ?_)
  intro hAbove
  have hPositive : 0 < f x₀ := hB.trans_lt hAbove
  have hProduct : g x₀ * f x₀ < f x₀ * f x₀ :=
    mul_lt_mul_of_pos_right (hg.trans_lt hAbove) hPositive
  have hReverse : f x₀ * f x₀ ≤ g x₀ * f x₀ := by
    simpa only [pow_two] using sub_nonneg.mp (hlap.trans hpde)
  exact (not_lt_of_ge hReverse) hProduct
