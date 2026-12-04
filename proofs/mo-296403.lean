import OMAStatements.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp hp_one
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp_one
  constructor
  · intro c
    have hmin : 0 ≤ min p (1 - p) := le_min hp hq
    have hdist : 1 ≤ |1 - c| + |c| := by
      linarith [le_abs_self (1 - c), le_abs_self c]
    calc
      min p (1 - p) ≤ min p (1 - p) * (|1 - c| + |c|) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hdist hmin
      _ ≤ p * |1 - c| + (1 - p) * |c| := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by simp [min_eq_left h]⟩
    · exact ⟨1, by simp [min_eq_right h]⟩
