import OMAStatements.S_mo_310754
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα hlt hzero _ hrec ⟨k, hk⟩
  cases k with
  | zero => grind
  | succ m =>
    let g (n : ℕ) := 2 * Real.sqrt α ^ n
    have gnonneg (n : ℕ) : 0 ≤ g n := by
      dsimp [g]
      positivity
    have gsq (n : ℕ) : g (n + 1) ^ 2 = α * g n ^ 2 := by
      simp only [g, pow_succ _ n, mul_pow, Real.sq_sqrt hα.le]
      ring
    have root (n : ℕ) : Real.sqrt (α * g n ^ 2) = g (n + 1) := by
      rw [← gsq, Real.sqrt_sq (gnonneg _)]
    have base : X (m + 1) = g 0 := by simpa [g] using hk
    have first : X (m + 2) = g 1 := by
      rw [hrec, show X (m + 1) = 2 from hk]
      simpa [g] using root 0
    have tail (n : ℕ) : X (m + 1 + n) = g n ∧ X (m + 1 + n + 1) = g (n + 1) := by
      induction n with
      | zero => exact ⟨base, first⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        change X ((m + 1 + n) + 2) = g ((n + 1) + 1)
        rw [hrec, ih.2, ih.1, ← gsq n, sub_self, zero_mul, zero_div, add_zero]
        exact root (n + 1)
    have hr : Real.sqrt α < 1 := by
      nlinarith [Real.sq_sqrt hα.le, Real.sqrt_nonneg α]
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg α) hr).const_mul (2 : ℝ)
    apply (tendsto_add_atTop_iff_nat (m + 1)).mp
    simpa only [Nat.add_comm _ (m + 1), fun n => (tail n).1, mul_zero] using
      (show Tendsto (fun n => g n) atTop (nhds (2 * 0)) from lim)
