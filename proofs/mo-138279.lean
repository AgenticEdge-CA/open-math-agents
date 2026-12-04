import OMAStatements.S_mo_138279

open Set

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  classical
  intro X E _ _ _ _ _ s e hs Z _ f p hf hp hp₀
  let b : s := e OnePoint.infty
  let D := unitInterval × s
  let x : D → E := fun q => q.2.val
  let t : D → ℝ := fun q => q.1.val
  let d : D → ℝ := fun q => ‖x q - b.val‖
  have hx : Continuous x := continuous_subtype_val.comp continuous_snd
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hd : Continuous d := (hx.sub continuous_const).norm
  have hd₀ (q : D) : 0 ≤ d q := norm_nonneg _
  have ht₀ (q : D) : 0 ≤ t q := q.1.property.1
  let c : D → ℝ := fun q => max (d q - t q) 0 / d q
  have hc₀ (q : D) : 0 ≤ c q := div_nonneg (le_max_right _ _) (hd₀ q)
  have hc₁ (q : D) : c q ≤ 1 := by
    by_cases h : d q = 0
    · simp [c, h]
    · exact (div_le_one (lt_of_le_of_ne (hd₀ q) (Ne.symm h))).2
        (max_le (sub_le_self _ (ht₀ q)) (hd₀ q))
  let r : D → E := fun q => b.val + c q • (x q - b.val)
  have hr_zero (q : D) (h : d q ≤ t q) : r q = b.val := by
    simp [r, c, max_eq_right (sub_nonpos.mpr h)]
  have hr_bound (q : D) : dist (r q) b.val ≤ d q := by
    rw [dist_eq_norm]
    change ‖b.val + c q • (x q - b.val) - b.val‖ ≤ d q
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc₀ q)]
    exact mul_le_of_le_one_left (hd₀ q) (hc₁ q)
  have hr : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases h : d q = 0
    · have hq : r q = b.val := hr_zero q (h ▸ ht₀ q)
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hd.continuousAt ε hε
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have hz' : dist (d z) (d q) < ε := hclose hz
      rw [h, Real.dist_eq, sub_zero, abs_of_nonneg (hd₀ z)] at hz'
      rw [hq]
      exact (hr_bound z).trans_lt hz'
    · have hc : ContinuousAt c q :=
        ((hd.sub ht).max continuous_const).continuousAt.div hd.continuousAt h
      exact continuousAt_const.add (hc.smul (hx.continuousAt.sub continuousAt_const))
  have hr_mem (q : D) : r q ∈ s := by
    have heq : r q = (1 - c q) • b.val + c q • x q := by
      simp only [r, smul_sub, sub_smul, one_smul]
      abel
    rw [heq]
    exact hs q.2.property (sub_nonneg.mpr (hc₁ q)) (hc₀ q) (sub_add_cancel _ _)
  let R : D → s := fun q => ⟨r q, hr_mem q⟩
  let u : D → unitInterval := fun q => ⟨max (t q - d q) 0,
    le_max_right _ _, max_le ((sub_le_self _ (hd₀ q)).trans q.1.property.2) zero_le_one⟩
  have hu : Continuous u := ((ht.sub hd).max continuous_const).subtype_mk _
  have hR (q : D) (h : d q ≤ t q) : R q = b := Subtype.ext (hr_zero q h)
  have hu_zero (q : D) (h : t q ≤ d q) : u q = 0 :=
    Subtype.ext (max_eq_right (sub_nonpos.mpr h))
  let g : s → Z := f ∘ e.symm
  have hg : Continuous g := hf.comp e.symm.continuous
  have hb : g b = p 0 := by simpa [g, b] using hp₀.symm
  let F : D → Z := fun q => if d q ≤ t q then p (u q) else g (R q)
  have hF : Continuous F := by
    apply (hp.comp hu).if _ (hg.comp (hr.subtype_mk hr_mem))
    intro q hq
    have h : d q = t q := frontier_le_subset_eq hd ht hq
    change p (u q) = g (R q)
    rw [hu_zero q h.ge, hR q h.le, hb]
  have hF₀ (y : s) : F (0, y) = g y := by
    let q : D := (0, y)
    have htime : t q = 0 := rfl
    have hR₀ : R q = y := by
      apply Subtype.ext
      change r q = x q
      by_cases h : d q = 0
      · have hxy : x q = b.val := sub_eq_zero.mp (norm_eq_zero.mp h)
        exact (hr_zero q (by rw [h, htime])).trans hxy.symm
      · have hc : c q = 1 := by simp [c, htime, max_eq_left (hd₀ q), h]
        simp [r, hc]
    change F q = g y
    by_cases h : d q ≤ t q
    · have hy : y = b := hR₀.symm.trans (hR q h)
      have hu₀ := hu_zero q (htime.symm ▸ hd₀ q)
      simp only [F, if_pos h, hu₀, hy, hb]
    · simp only [F, if_neg h, hR₀]
  have hFb (v : unitInterval) : F (v, b) = p v := by
    let q : D := (v, b)
    have hdist : d q = 0 := by simp [d, x, q]
    have hle : d q ≤ t q := hdist.symm ▸ ht₀ q
    have huv : u q = v := Subtype.ext (by
      change max (t q - d q) 0 = t q
      rw [hdist, sub_zero, max_eq_left (ht₀ q)])
    change F q = p v
    simp only [F, if_pos hle, huv]
  refine ⟨fun q => F (q.1, e q.2),
    hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)), ?_, hFb⟩
  intro y
  simpa [g] using hF₀ (e y)
