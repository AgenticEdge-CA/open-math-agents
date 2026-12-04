import OMAStatements.S_mo_364876

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hp i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (hp i) (hX i))
