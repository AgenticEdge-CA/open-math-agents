import OMAStatements.S_mo_415025
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.Ring

open Filter
open scoped BigOperators Topology

private theorem padic_factorial_tendsto_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
  have powers : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  rw [Metric.tendsto_atTop] at powers ⊢
  intro ε hε
  obtain ⟨k, hk⟩ := powers ε hε
  have bound : ‖(p : ℚ_[p]) ^ k‖ < ε := by
    simpa only [dist_zero_right] using hk k le_rfl
  refine ⟨p ^ k, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos k) hn
  have factorization : (n.factorial : ℚ_[p]) = (p : ℚ_[p]) ^ k * (m : ℚ_[p]) := by
    exact_mod_cast hm
  rw [dist_zero_right, factorization, norm_mul]
  calc
    _ ≤ ‖(p : ℚ_[p]) ^ k‖ * 1 :=
      mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one ℚ_[p] m) (norm_nonneg _)
    _ < ε := by simpa only [mul_one] using bound

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  let f : ℕ → ℚ_[p] := fun n => n.factorial
  have factorial_succ (n : ℕ) : f (n + 1) = ((n : ℚ_[p]) + 1) * f n := by
    simp [f, Nat.factorial_succ]
  have first_sum (N : ℕ) :
      (∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])) = f N - 1 := by
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, factorial_succ, Nat.cast_mul]
      change f N - 1 + (N : ℚ_[p]) * f N = ((N : ℚ_[p]) + 1) * f N - 1
      ring
  have second_sum (N : ℕ) :
      (∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])) =
        f (N + 1) - 2 * f N + 1 := by
    induction N with
    | zero =>
      simp [f, Nat.factorial_succ]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, factorial_succ (N + 1), factorial_succ N]
      push_cast
      change ((N : ℚ_[p]) + 1) * f N - 2 * f N + 1 +
          f N * ((N : ℚ_[p]) ^ 2 + 1) =
        ((N : ℚ_[p]) + 1 + 1) * (((N : ℚ_[p]) + 1) * f N) -
          2 * (((N : ℚ_[p]) + 1) * f N) + 1
      ring
  have hf : Tendsto f atTop (𝓝 0) := padic_factorial_tendsto_zero p
  have hf_succ : Tendsto (fun n => f (n + 1)) atTop (𝓝 0) :=
    hf.comp (tendsto_add_atTop_nat 1)
  simp only [first_sum, second_sum]
  constructor
  · simpa only [zero_sub] using hf.sub (tendsto_const_nhds (x := (1 : ℚ_[p])))
  · have h₂ := (tendsto_const_nhds (f := atTop) (x := (2 : ℚ_[p]))).mul hf
    simpa only [mul_zero, sub_zero, zero_add] using
      (hf_succ.sub h₂).add (tendsto_const_nhds (x := (1 : ℚ_[p])))
