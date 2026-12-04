import OMAStatements.S_mo_460581
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  let u : Fin 2 → ℝ := ![a, b]
  have entry (i j : Fin 2) : P i j = u i * u j := by
    fin_cases i <;> fin_cases j <;> simp [P, u, pow_two, mul_comm]
  have unit : ∑ k, u k * u k = 1 := by
    simpa [Fin.sum_univ_two, u, pow_two] using h
  have idempotent : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, entry]
    calc
      (∑ k, (u i * u k) * (u k * u j)) =
          ∑ k, (u i * u j) * (u k * u k) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = u i * u j := by rw [← Finset.mul_sum, unit, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, entry, mul_comm]
  · rw [idempotent, idempotent, sub_self]
  · intro v
    have quadratic :
        (∑ i, ∑ j, v i * P i j * v j) = (∑ i, v i * u i) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [entry]
      ring
    rw [quadratic]
    exact sq_nonneg _
