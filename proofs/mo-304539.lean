import OMAStatements.S_mo_304539
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped BigOperators

-- Average the conjugates as suggested by Neil Strickland on MathOverflow 304539.

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := by
  classical
  intro G V _ _ _ _ _ ρ hIrred
  let E := V →L[ℂ] V
  let a : ℂ := (Fintype.card G : ℂ)⁻¹
  refine ⟨‖a‖ * ∑ g : G, ‖ρ g⁻¹‖, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro B ε hε hB
  rcases subsingleton_or_nontrivial V with hV | hV
  · let _ := hV
    refine ⟨0, ?_⟩
    have hzero : B - (0 : ℂ) • (1 : E) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hε
  · let _ := hV
    let term (g : G) : E := ρ g * B * ρ g⁻¹
    let S : E := ∑ g : G, term g
    have hComm (h : G) : ρ h * S = S * ρ h := by
      have hShift (g : G) : ρ h * term g = term (h * g) * ρ h := by
        have hInv : (h * g)⁻¹ * h = g⁻¹ := by simp [mul_inv_rev, mul_assoc]
        calc
          ρ h * term g = ρ (h * g) * B * ρ g⁻¹ := by
            simp only [term, map_mul, mul_assoc]
          _ = term (h * g) * ρ h := by
            simp only [term, mul_assoc, ← map_mul, hInv]
      calc
        ρ h * S = ∑ g : G, ρ h * term g := Finset.mul_sum _ _ _
        _ = ∑ g : G, term (h * g) * ρ h := Finset.sum_congr rfl fun g _ => hShift g
        _ = ∑ g : G, term g * ρ h := Equiv.sum_comp (Equiv.mulLeft h) (fun g => term g * ρ h)
        _ = S * ρ h := (Finset.sum_mul _ _ _).symm
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue S.toLinearMap
    have hStable : ∀ g v, v ∈ Module.End.eigenspace S.toLinearMap μ →
        ρ g v ∈ Module.End.eigenspace S.toLinearMap μ := by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change S v = μ • v at hv
      change S (ρ g v) = μ • ρ g v
      calc
        S (ρ g v) = ρ g (S v) := congrArg (fun T : E => T v) (hComm g).symm
        _ = μ • ρ g v := by rw [hv, map_smul]
    have hTop := (hIrred _ hStable).resolve_left hμ
    have hScalar : S = μ • (1 : E) := by
      ext v
      have hv : v ∈ Module.End.eigenspace S.toLinearMap μ := by
        rw [hTop]
        exact Submodule.mem_top
      exact Module.End.mem_eigenspace_iff.mp hv
    have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hConst : a • (∑ _g : G, B) = B := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      simp [a, hCard]
    have hDiff (g : G) : B - term g = (B * ρ g - ρ g * B) * ρ g⁻¹ := by
      have hOne : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [sub_mul, mul_assoc B, hOne, mul_one]
    have hSum : B - (a * μ) • (1 : E) = a • ∑ g : G, (B - term g) := by
      rw [Finset.sum_sub_distrib, smul_sub, hConst, ← smul_smul]
      change B - a • (μ • (1 : E)) = B - a • S
      rw [hScalar]

    refine ⟨a * μ, ?_⟩
    calc
      ‖B - (a * μ) • (1 : E)‖ = ‖a‖ * ‖∑ g : G, (B - term g)‖ := by rw [hSum, norm_smul]
      _ ≤ ‖a‖ * ∑ g : G, (ε * ‖ρ g⁻¹‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
        rw [hDiff]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB g) (norm_nonneg _))
      _ = (‖a‖ * ∑ g : G, ‖ρ g⁻¹‖) * ε := by
        rw [← Finset.mul_sum]
        ac_rfl
