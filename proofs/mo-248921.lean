import OMAStatements.S_mo_248921

open scoped BigOperators
open OMA.S_mo_248921

private theorem l1_le_sqrt_card_mul_l2 {n : ℕ} (v : Fin n → ℝ) :
    l1 v ≤ Real.sqrt n * l2 v := by
  have hv : 0 ≤ l2 v := Real.sqrt_nonneg _
  have hvSq : l2 v ^ 2 = ∑ i, (v i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
  apply (sq_le_sq₀ (Finset.sum_nonneg fun i _ => abs_nonneg (v i))
    (mul_nonneg (Real.sqrt_nonneg _) hv)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hvSq]
  simpa [l1, nsmul_eq_mul, sq_abs] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |v i|))

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ ha _ hopt
  dsimp only
  obtain ⟨hsplit, hminimum⟩ := hopt
  have hLower (δ : ℝ) (hδ : 0 ≤ δ) (hδa : ∀ i, δ ≤ a i) :
      (Real.sqrt n - t) * (Real.sqrt n * δ) ≤ l1 a - (l1 u + t * l2 v) := by
    let w : Fin n → ℝ := fun _ => δ
    have hL1 : l1 (a - w) = l1 a - (n : ℝ) * δ := by
      unfold l1
      simp only [Pi.sub_apply, w, abs_of_nonneg (sub_nonneg.mpr (hδa _)),
        abs_of_pos (ha _), Finset.sum_sub_distrib]
      simp [nsmul_eq_mul]
    have hL2 : l2 w = Real.sqrt n * δ := by
      simp [l2, w, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    have htest := hminimum w
    rw [hL1, hL2] at htest
    have hcard : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith only [htest, congrArg (fun r : ℝ => r * δ) hcard]
  have hNonneg : 0 ≤ l1 a - (l1 u + t * l2 v) := by
    simpa using hLower 0 le_rfl (fun i => (ha i).le)
  have hTriangle : l1 a ≤ l1 u + l1 v := by
    rw [← hsplit]
    unfold l1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)
  have hUpper : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v := by
    have h := l1_le_sqrt_card_mul_l2 v
    rw [sub_mul]
    linarith only [hTriangle, h]
  refine ⟨⟨hNonneg, hUpper⟩, hLower, ?_⟩
  intro ht
  have hy : l2 v = 0 := by
    apply le_antisymm _ (Real.sqrt_nonneg _)
    by_contra! hy
    have hnegative := mul_neg_of_neg_of_pos (sub_neg.mpr ht) hy
    exact (not_lt_of_ge (hNonneg.trans hUpper)) hnegative
  refine ⟨?_, hy⟩
  rw [hy, mul_zero] at hNonneg hUpper
  linarith only [hNonneg, hUpper]
