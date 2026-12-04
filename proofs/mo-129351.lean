import OMAStatements.S_mo_129351
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open InnerProductSpace
open scoped BigOperators

private theorem orthonormal_sum_norm_le {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type} [Fintype ι] {u : ι → H}
    (hu : Orthonormal ℂ u) (x : H) :
    ‖∑ i, inner ℂ (u i) x • u i‖ ≤ ‖x‖ := by
  let c (i : ι) := inner ℂ (u i) x
  let p : H := ∑ i, c i • u i
  have hp : inner ℂ p p = inner ℂ p x := by
    calc
      inner ℂ p p = ∑ i, star (c i) * c i := hu.inner_sum c c Finset.univ
      _ = inner ℂ p x := by
        rw [show p = ∑ i, c i • u i from rfl, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left]
        rfl
  have h : ‖p‖ * ‖p‖ ≤ ‖p‖ * ‖x‖ := by
    calc
      ‖p‖ * ‖p‖ = (inner ℂ p p).re := (inner_self_eq_norm_mul_norm (𝕜 := ℂ) p).symm
      _ ≤ ‖inner ℂ p p‖ := Complex.re_le_norm _
      _ ≤ ‖p‖ * ‖x‖ := hp ▸ norm_inner_le_norm (𝕜 := ℂ) p x
  change ‖p‖ ≤ ‖x‖
  by_cases hzero : ‖p‖ = 0
  · rw [hzero]
    exact norm_nonneg x
  · have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hzero)
    exact le_of_mul_le_mul_left h hpos

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let u : Fin (n + 1) → H := fun i => v i.val
  have hu : Orthonormal ℂ u := hv.comp Fin.val Fin.val_injective
  let a (i : Fin (n + 1)) : H →L[ℂ] H := rankOne ℂ (u i) (v 0)
  let b (i : Fin (n + 1)) : H →L[ℂ] H := rankOne ℂ (v 0) (u i)
  refine ⟨a, b, ?_, ?_⟩
  · intro X Y hX hY
    let c := inner ℂ (v 0) (X (v 0))
    have hc : ‖c‖ ≤ 1 := by
      calc
        ‖c‖ ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
        _ = ‖X (v 0)‖ := by rw [hv.norm_eq_one 0, one_mul]
        _ ≤ ‖X‖ * ‖v 0‖ := X.le_opNorm _
        _ ≤ 1 := by simpa only [hv.norm_eq_one 0, mul_one] using hX
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    have heval : (∑ i, a i * X * b i * Y) z =
        c • ∑ i, inner ℂ (u i) (Y z) • u i := by
      rw [sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, b, c, smul_smul, mul_comm]
    rw [heval, norm_smul]
    calc
      ‖c‖ * ‖∑ i, inner ℂ (u i) (Y z) • u i‖
          ≤ 1 * ‖∑ i, inner ℂ (u i) (Y z) • u i‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = ‖∑ i, inner ℂ (u i) (Y z) • u i‖ := one_mul _
      _ ≤ ‖Y z‖ := orthonormal_sum_norm_le hu _
      _ ≤ ‖Y‖ * ‖z‖ := Y.le_opNorm _
      _ ≤ ‖z‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (norm_nonneg z)
  · have heval : (∑ i, b i * a i) (v 0) = (n + 1) • v 0 := by
      have hbase : inner ℂ (v 0) (v 0) = 1 :=
        inner_self_eq_one_of_norm_eq_one (hv.norm_eq_one 0)
      have hunit (i : Fin (n + 1)) : inner ℂ (u i) (u i) = 1 :=
        inner_self_eq_one_of_norm_eq_one (hu.norm_eq_one i)
      rw [sum_apply]
      calc
        (∑ i, (b i * a i) (v 0)) = ∑ _ : Fin (n + 1), v 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change b i (a i (v 0)) = v 0
          simp only [a, b, rankOne_apply, hbase, hunit, one_smul]
        _ = (n + 1) • v 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hn : ‖(∑ i, b i * a i) (v 0)‖ = (n + 1 : ℝ) := by
      rw [heval, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, RCLike.norm_natCast,
        hv.norm_eq_one 0, mul_one, Nat.cast_add, Nat.cast_one]
    simpa only [hn, hv.norm_eq_one 0, mul_one] using
      (∑ i, b i * a i).le_opNorm (v 0)
