import OMAStatements.S_arxiv_2407_04837

-- Problem: Self-similar sets and Lipschitz graphs
-- Upstream: formal-conjectures statements/arxiv-2407.04837.lean:0 (declaration OMA.S_arxiv_2407_04837.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hC hCne hCeq
  apply le_antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ (Set.range p))
    set K := convexHull ℝ (Set.range p)
    have ⟨c₀, hc₀⟩ := hCne
    have hc₀' : c₀ ∈ ⋃ i, OMA.S_arxiv_2407_04837.homothety (r i) (p i) '' C := by
      rwa [← hCeq]
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hc₀'
    have hKne : K.Nonempty := ⟨p i₀, subset_convexHull ℝ (Set.range p) ⟨i₀, rfl⟩⟩
    have hKcompact : IsCompact K := by
      simpa [K] using (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)
    have hKclosed : IsClosed K := hKcompact.isClosed
    obtain ⟨x₀, hx₀C, hx₀max⟩ :=
      hC.exists_isMaxOn hCne (Metric.continuous_infDist_pt (s := K)).continuousOn
    have hinf_zero : Metric.infDist x₀ K = 0 := by
      by_contra hne
      have hpos : 0 < Metric.infDist x₀ K :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
      have hx₀' : x₀ ∈ ⋃ i, OMA.S_arxiv_2407_04837.homothety (r i) (p i) '' C := by
        rwa [← hCeq]
      rw [Set.mem_iUnion] at hx₀'
      obtain ⟨i, x₁, hx₁C, hx₁eq⟩ := hx₀'
      have htpos : (0 : ℝ) < (r i : ℝ) := (hr i).1
      have htlt : (r i : ℝ) < 1 := (hr i).2
      have hle_x₁ : Metric.infDist x₀ K / (r i : ℝ) ≤ Metric.infDist x₁ K := by
        rw [Metric.le_infDist hKne]
        intro y hyK
        have hy'K : (r i : ℝ) • y + (1 - (r i : ℝ)) • p i ∈ K :=
          (convex_convexHull ℝ (Set.range p)) hyK
            (subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩)
            (le_of_lt htpos) (by linarith) (by ring)
        have hdist : dist x₀ ((r i : ℝ) • y + (1 - (r i : ℝ)) • p i) = (r i : ℝ) * dist x₁ y := by
          rw [← hx₁eq]
          change dist ((r i : ℝ) • x₁ + (1 - (r i : ℝ)) • p i)
            ((r i : ℝ) • y + (1 - (r i : ℝ)) • p i) = (r i : ℝ) * dist x₁ y
          rw [dist_eq_norm, dist_eq_norm]
          have hsub : ((r i : ℝ) • x₁ + (1 - (r i : ℝ)) • p i) -
              ((r i : ℝ) • y + (1 - (r i : ℝ)) • p i) = (r i : ℝ) • (x₁ - y) := by
            module
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt htpos)]
        have hinf_le : Metric.infDist x₀ K ≤ (r i : ℝ) * dist x₁ y := by
          rw [← hdist]
          exact Metric.infDist_le_dist_of_mem hy'K
        exact (div_le_iff₀ htpos).mpr (by linarith)
      have hmul : Metric.infDist x₀ K ≤ Metric.infDist x₁ K * (r i : ℝ) :=
        (div_le_iff₀ htpos).mp hle_x₁
      have hle_max : Metric.infDist x₁ K ≤ Metric.infDist x₀ K := hx₀max hx₁C
      nlinarith
    intro x hxC
    have hx_inf : Metric.infDist x K = 0 := by
      have h1 : Metric.infDist x K ≤ Metric.infDist x₀ K := hx₀max hxC
      have h2 : 0 ≤ Metric.infDist x K := Metric.infDist_nonneg
      linarith
    have hx_cl : x ∈ closure K := (Metric.mem_closure_iff_infDist_zero hKne).mpr hx_inf
    rwa [hKclosed.closure_eq] at hx_cl
  · apply convexHull_mono
    rintro _ ⟨i, rfl⟩
    have ⟨c₀, hc₀⟩ := hCne
    let u : ℕ → OMA.S_arxiv_2407_04837.Plane := fun k => ((r i : ℝ) ^ k) • (c₀ - p i) + p i
    have hu_mem : ∀ k, u k ∈ C := by
      intro k
      induction k with
      | zero => simpa [u] using hc₀
      | succ k ih =>
        have hstep : OMA.S_arxiv_2407_04837.homothety (r i) (p i) (u k) = u (k + 1) := by
          change (r i : ℝ) • (((r i : ℝ) ^ k) • (c₀ - p i) + p i) + (1 - (r i : ℝ)) • p i =
            ((r i : ℝ) ^ (k + 1)) • (c₀ - p i) + p i
          rw [pow_succ']
          module
        rw [← hstep, hCeq]
        exact Set.mem_iUnion.mpr ⟨i, u k, ih, rfl⟩
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (p i)) := by
      have hpow : Filter.Tendsto (fun k : ℕ => (r i : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (r i).coe_nonneg (hr i).2
      have hsmul := hpow.smul_const (c₀ - p i)
      have hadd := hsmul.add_const (p i)
      simpa [u] using hadd
    exact hC.isClosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
