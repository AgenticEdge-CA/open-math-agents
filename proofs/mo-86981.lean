import OMAStatements.S_mo_86981
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero, Matrix.linearIndependent_cols_iff_isUnit,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  · intro C
    rw [Matrix.det_mul, Matrix.det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    have hdet : (U.map (Int.castRingHom ℝ)).det = (U.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det U).symm
    have habs : |(U.det : ℝ)| = 1 := by
      rcases Int.isUnit_eq_one_or hU with h | h <;> simp [h]
    rw [Matrix.det_mul, abs_mul, hdet, habs, one_mul]
