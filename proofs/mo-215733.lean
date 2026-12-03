import OMAStatements.S_mo_215733

open scoped BigOperators
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  classical
  intro n A hdet
  dsimp only
  intro x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, _, hk⟩, hx⟩
    exact ⟨hx, k, hk⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨⟨k, Fintype.mem_piFinset.mpr ?_, hk⟩, hx⟩
    intro i
    have hunit : IsUnit A.det := hdet.symm ▸ isUnit_one
    have hcoeff : A⁻¹ *ᵥ x = fun j => (k j : ℝ) := by
      rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
    have hbound : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      rw [← congrFun hcoeff i]
      change |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j|
      calc
        |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j * x j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A⁻¹ i j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (A⁻¹ i j))
    have hfloor : |k i| ≤ ⌊∑ j, |A⁻¹ i j|⌋ :=
      Int.le_floor.mpr (by simpa only [Int.cast_abs] using hbound)
    exact Finset.mem_Icc.mpr (abs_le.mp hfloor)
