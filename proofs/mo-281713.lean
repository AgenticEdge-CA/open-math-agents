import OMAStatements.S_mo_281713

open OMA.S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem matrix_le_norm_smul_one {n : ℕ} {X : Mat n} (hX : 0 ≤ X) :
    X ≤ ‖X‖ • (1 : Mat n) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (IsSelfAdjoint.of_nonneg hX).le_algebraMap_norm_self

private theorem geometric_sum_bounds {n : ℕ} (A : Mat n) (hA : 0 ≤ A)
    (hNorm : ‖A‖ < 1) (t : ℕ) :
    (1 : Mat n) ≤ partialSum A t ∧
      partialSum A t ≤ totalSum A ∧
      (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ partialSum A t := by
  have hPow (k : ℕ) : 0 ≤ A ^ k := CStarAlgebra.pow_nonneg hA k
  have hOne : (1 : Mat n) ≤ partialSum A t := by
    unfold partialSum
    simpa only [pow_zero] using
      (Finset.single_le_sum (fun k _ ↦ hPow k) (Finset.mem_range_succ_iff.mpr (Nat.zero_le t)))
  have hSummable : Summable (fun k : ℕ ↦ A ^ k) :=
    summable_geometric_of_norm_lt_one hNorm
  have hShift : Summable (fun k : ℕ ↦ A ^ (k + (t + 1))) :=
    (summable_nat_add_iff (t + 1)).2 hSummable
  have hSplit : partialSum A t + (∑' k : ℕ, A ^ (k + (t + 1))) = totalSum A :=
    hSummable.sum_add_tsum_nat_add (t + 1)
  let q := ‖A‖ ^ (t + 1)
  have hUpper : A ^ (t + 1) ≤ q • (1 : Mat n) :=
    (matrix_le_norm_smul_one (hPow _)).trans (smul_le_smul_of_nonneg_right (norm_pow_le' A (Nat.succ_pos t)) zero_le_one)
  -- Each term of the tail is bounded by the corresponding scaled term of the full sum.
  have hTerm (k : ℕ) : A ^ (k + (t + 1)) ≤ q • A ^ k := by
    have hComm : Commute (A ^ k) (q • (1 : Mat n) - A ^ (t + 1)) :=
      ((Commute.one_right (A ^ k)).smul_right q).sub_right ((Commute.refl A).pow_pow k (t + 1))
    have hProduct := hComm.mul_nonneg (hPow k) (sub_nonneg.mpr hUpper)
    rwa [mul_sub, mul_smul_comm, mul_one, ← pow_add, sub_nonneg] at hProduct
  have hTail : (∑' k : ℕ, A ^ (k + (t + 1))) ≤ q • totalSum A := by
    rw [totalSum, ← hSummable.tsum_const_smul q]
    exact hShift.tsum_le_tsum hTerm (hSummable.const_smul q)
  refine ⟨hOne, ?_, ?_⟩
  · rw [← hSplit]
    exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ hPow _)
  · change (1 - q) • totalSum A ≤ partialSum A t
    rw [sub_smul, one_smul, sub_le_iff_le_add]
    calc
      totalSum A = partialSum A t + (∑' k : ℕ, A ^ (k + (t + 1))) := hSplit.symm
      _ ≤ partialSum A t + q • totalSum A := add_le_add_right hTail (partialSum A t)

private theorem gamma_isLeast {n : ℕ} {X Y : Mat n}
    (hX : 0 ≤ X) (hY : (1 : Mat n) ≤ Y) :
    IsLeast (scales X Y) (gamma X Y) := by
  have hClosed : IsClosed (scales X Y) := by
    change IsClosed ({c : ℝ | 1 ≤ c} ∩ {c : ℝ | X ≤ c • Y})
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (continuous_id.smul continuous_const))
  have hBounds : BddBelow (scales X Y) := ⟨1, fun _ hc ↦ hc.1⟩
  let c := max 1 ‖X‖
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  have hFeasible : c ∈ scales X Y :=
    ⟨le_max_left _ _, (matrix_le_norm_smul_one hX).trans
      ((smul_le_smul_of_nonneg_right (le_max_right _ _) zero_le_one).trans
        (smul_le_smul_of_nonneg_left hY hc))⟩
  exact hClosed.isLeast_csInf ⟨c, hFeasible⟩ hBounds

private theorem scale_div_bound {n : ℕ} {X Y Z : Mat n} {c d : ℝ}
    (hd : 0 < d) (h : d • X ≤ c • Y) (hYZ : Y ≤ Z) (hc : 0 ≤ c) :
    X ≤ (c / d) • Z := by
  have hScaled := smul_le_smul_of_nonneg_left
    (h.trans (smul_le_smul_of_nonneg_left hYZ hc)) (inv_nonneg.mpr hd.le)
  simpa only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul, div_eq_mul_inv, mul_comm d⁻¹ c]
    using hScaled

theorem OMA.solution : type_of% @OMA.S_mo_281713.main := by
  intro n A B _ hA hB hNormA hNormB _ _ _ _ t
  dsimp only
  obtain ⟨hOneA, hAupper, hAlower⟩ := geometric_sum_bounds A hA hNormA t
  obtain ⟨hOneB, hBupper, hBlower⟩ := geometric_sum_bounds B hB hNormB t
  have hFinite := gamma_isLeast (zero_le_one.trans hOneA) hOneB
  have hTotal := gamma_isLeast (zero_le_one.trans (hOneA.trans hAupper)) (hOneB.trans hBupper)
  obtain ⟨hFiniteOne, hFiniteLe⟩ := hFinite.1
  obtain ⟨hTotalOne, hTotalLe⟩ := hTotal.1
  let a := 1 - ‖A‖ ^ (t + 1)
  let b := 1 - ‖B‖ ^ (t + 1)
  have ha : 0 < a := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hNormA (Nat.succ_ne_zero t))
  have hb : 0 < b := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hNormB (Nat.succ_ne_zero t))
  have haOne : a ≤ 1 := sub_le_self _ (pow_nonneg (norm_nonneg _) _)
  have hbOne : b ≤ 1 := sub_le_self _ (pow_nonneg (norm_nonneg _) _)
  refine ⟨hFinite, hTotal, ?_, ?_⟩
  · have hLeast := hTotal.2
        (show gamma (partialSum A t) (partialSum B t) / a ∈ scales (totalSum A) (totalSum B) from
          ⟨(le_div_iff₀ ha).2 (by simpa using haOne.trans hFiniteOne),
            scale_div_bound ha (hAlower.trans hFiniteLe) hBupper (zero_le_one.trans hFiniteOne)⟩)
    change a * gamma (totalSum A) (totalSum B) ≤ _
    rw [mul_comm a]
    exact (le_div_iff₀ ha).mp hLeast
  · apply hFinite.2
    exact ⟨(le_div_iff₀ hb).2 (by simpa using hbOne.trans hTotalOne),
      scale_div_bound hb
        (calc
          b • partialSum A t ≤ b • totalSum A := smul_le_smul_of_nonneg_left hAupper hb.le
          _ ≤ b • (gamma (totalSum A) (totalSum B) • totalSum B) :=
            smul_le_smul_of_nonneg_left hTotalLe hb.le
          _ = gamma (totalSum A) (totalSum B) • (b • totalSum B) := smul_comm _ _ _)
        hBlower (zero_le_one.trans hTotalOne)⟩
