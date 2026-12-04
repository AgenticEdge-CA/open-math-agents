import OMAStatements.S_arxiv_2104_11686

open Set MeasureTheory
open scoped BigOperators

private theorem cutoff_intersection {a z : ℝ} (ha : 0 ≤ a) :
    Ioi a ∩ Ioc 0 z = Ioc a z := by
  ext t
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans_lt h.1, h.2⟩⟩

private theorem integral_cutoff_power {a z p : ℝ} (ha : 0 ≤ a) (haz : a ≤ z)
    (hp : 0 < p) :
    (∫ t in (0 : ℝ)..z, (Ioi a).indicator (fun x => (z - x) ^ (p - 1)) t) =
      (z - a) ^ p / p := by
  rw [intervalIntegral.integral_of_le (ha.trans haz), MeasureTheory.integral_indicator
    measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, cutoff_intersection ha,
    ← intervalIntegral.integral_of_le haz]
  have hreflect := intervalIntegral.integral_comp_sub_left
    (f := fun x : ℝ => x ^ (p - 1)) (a := a) (b := z) z
  rw [hreflect, sub_self, integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  rw [sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  classical
  intro σ hσ hfinite p z hp hz
  let cutoff := (hfinite z).toFinset
  let kernel (j : ℕ) : ℝ → ℝ :=
    (Ioi (σ j)).indicator (fun t => (z - t) ^ (p - 1))
  have mem_cutoff (j : ℕ) : j ∈ cutoff ↔ σ j < z := Set.Finite.mem_toFinset _
  have power_integrable : IntervalIntegrable (fun t : ℝ => (z - t) ^ (p - 1)) volume 0 z := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := z) (b := 0)
      (by linarith : -1 < p - 1)
    simpa using h.comp_sub_left z
  have kernel_integrable (j : ℕ) (_ : j ∈ cutoff) :
      IntervalIntegrable (kernel j) volume 0 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
    change IntegrableOn ((Ioi (σ j)).indicator _) (Ioc 0 z) volume
    rw [integrableOn_indicator_iff measurableSet_Ioi]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp power_integrable).mono_set
      inter_subset_right
  have count_eq (t : ℝ) (ht : t ≤ z) :
      OMA.S_arxiv_2104_11686.spectralCount σ t =
        ∑ j ∈ cutoff, if σ j < t then (1 : ℝ) else 0 := by
    unfold OMA.S_arxiv_2104_11686.spectralCount
    apply tsum_eq_sum
    intro j hj
    exact if_neg (fun h => hj ((mem_cutoff j).mpr (h.trans_le ht)))
  calc
    (∑' j, (max (z - σ j) 0) ^ p) = ∑ j ∈ cutoff, (z - σ j) ^ p := by
      rw [tsum_eq_sum (s := cutoff)]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [max_eq_left (sub_nonneg.mpr ((mem_cutoff j).mp hj).le)]
      · intro j hj
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (mem_cutoff j).mpr hj))),
          Real.zero_rpow hp.ne']
    _ = p * (∑ j ∈ cutoff, ∫ t in (0 : ℝ)..z, kernel j t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_cutoff_power (hσ j) ((mem_cutoff j).mp hj).le hp]
      exact (mul_div_cancel₀ _ hp.ne').symm
    _ = p * ∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * OMA.S_arxiv_2104_11686.spectralCount σ t := by
      rw [← intervalIntegral.integral_finsetSum kernel_integrable]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hz.le] at ht
      change (∑ j ∈ cutoff, kernel j t) = _ * OMA.S_arxiv_2104_11686.spectralCount σ t
      rw [count_eq t ht.2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : σ j < t <;> simp [kernel, h]
