import OMAStatements.S_mo_434656
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q hplus hminus
  have rem_iff {D : ℂ[X]} (hD : D.Monic) : P %ₘ D = Q %ₘ D ↔ D ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd hD, sub_modByMonic, sub_eq_zero]
  have hdplus : (X ^ n + C s) ∣ P - Q :=
    (rem_iff (monic_X_pow_add_C s (Nat.ne_of_gt hn))).mp hplus
  have hdminus : (X ^ n - C s) ∣ P - Q :=
    (rem_iff (monic_X_pow_sub_C s (Nat.ne_of_gt hn))).mp hminus
  have hcoprime : IsCoprime (X ^ n + C s) (X ^ n - C s) := by
    have hsum : s + s ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) hs
    refine ⟨C (s + s)⁻¹, -C (s + s)⁻¹, ?_⟩
    calc
      _ = C (s + s)⁻¹ * (C s + C s) := by ring
      _ = 1 := by rw [← map_add, ← map_mul, inv_mul_cancel₀ hsum, map_one]
  have hproduct : (X ^ n + C s) * (X ^ n - C s) ∣ P - Q := by
    obtain ⟨R, hR⟩ := hdplus
    have hRminus : (X ^ n - C s) ∣ R :=
      hcoprime.symm.dvd_of_dvd_mul_left (hR ▸ hdminus)
    rw [hR]
    exact mul_dvd_mul_left _ hRminus
  apply (rem_iff (monic_X_pow_sub_C (s ^ 2) (Nat.ne_of_gt (by omega : 0 < 2 * n)))).mpr
  convert hproduct using 1
  rw [pow_mul, map_pow]
  ring
