import OMAStatements.S_mo_334657
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_334657

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have evalP (z : ℂ) : P.eval z = (z ^ 5 - z) ^ 4 := by
    simp [P]
  have evalDerivative (z : ℂ) :
      (derivative P).eval z = 4 * (z ^ 5 - z) ^ 3 * (5 * z ^ 4 - 1) := by
    simp [P, derivative_pow, derivative_sub]
  have criticalValue (z : ℂ) (hz : z ^ 4 = 1 / 5) :
      P.eval z = 256 / 3125 := by
    have hlinear : z ^ 5 - z = (-4 / 5) * z := by
      rw [show z ^ 5 = z ^ 4 * z by ring, hz]
      ring
    rw [evalP, hlinear, mul_pow, hz]
    norm_num
  constructor
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hderivative, rfl⟩
      rw [evalDerivative] at hderivative
      rcases mul_eq_zero.mp hderivative with hzero | hfactor
      · have hp : (z ^ 5 - z) ^ 3 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (by norm_num)
        left
        rw [evalP, eq_zero_of_pow_eq_zero hp, zero_pow (by decide)]
      · right
        apply criticalValue
        apply (eq_div_iff (by norm_num : (5 : ℂ) ≠ 0)).2
        rw [mul_comm]
        exact sub_eq_zero.mp hfactor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [evalDerivative], by simp [evalP]⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (n := 4) (by decide)
        refine ⟨z, ?_, criticalValue z hz⟩
        rw [evalDerivative, hz]
        norm_num
  · intro z hz
    rw [evalP, sub_eq_zero.mp hz, one_pow]
