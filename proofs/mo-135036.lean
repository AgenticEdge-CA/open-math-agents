import OMAStatements.S_mo_135036
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  dsimp only
  have spatial (x t : ℝ) :
      deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) x =
        (1 - t) * (1 + x ^ 2)⁻¹ := by
    simpa using
      ((hasDerivAt_const x (10 : ℝ)).add
        ((Real.hasDerivAt_arctan' x).const_mul (1 - t))).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht ht'
    have hbase : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hquad : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)
      change HasDerivAt (fun y : ℝ => 1 + y ^ 2) _ x at hd
      simpa using hd
    have hsecond :
        deriv (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) x =
          -(2 * x * (1 - t) / (1 + x ^ 2) ^ 2) := by
      have hd := ((hquad.inv hbase).const_mul (1 - t)).deriv
      change deriv (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) x = _ at hd
      rw [hd]
      ring
    have htime :
        deriv (fun s : ℝ => 10 + (1 - s) * Real.arctan x) t = -Real.arctan x := by
      simpa using
        ((hasDerivAt_const t (10 : ℝ)).add
          (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x))).deriv
    have ha : |Real.arctan x| ≤ 2 :=
      abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four],
        by linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]⟩
    have hb : |1 - t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hab : |(1 - t) * Real.arctan x| ≤ 4 := by
      rw [abs_mul]
      calc
        |1 - t| * |Real.arctan x| ≤ 2 * 2 :=
          mul_le_mul hb ha (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hu : 10 + (1 - t) * Real.arctan x ≠ 0 := by
      have hl := (abs_le.mp hab).1
      exact ne_of_gt (by linarith)
    rw [show (deriv fun y : ℝ => 10 + (1 - t) * Real.arctan y) =
      (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) from funext fun y => spatial y t]
    rw [hsecond, htime, div_mul_cancel₀ _ hu]
    ring
  · intro x y hxy
    simpa using add_le_add_left (Real.arctan_strictMono.monotone hxy) (10 : ℝ)
  · intro t ht ht' x y hxy
    exact neg_le_neg (Real.arctan_strictMono.monotone hxy)
  · intro h
    have h01 := h (show (0 : ℝ) ≤ 1 by norm_num)
    have hlt := Real.arctan_strictMono (show (0 : ℝ) < 1 by norm_num)
    change 10 + (1 - (2 : ℝ)) * Real.arctan 0 ≤
      10 + (1 - (2 : ℝ)) * Real.arctan 1 at h01
    linarith
