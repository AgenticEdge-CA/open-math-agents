import OMAStatements.S_arxiv_2212_11995

open Filter
open scoped Topology

-- Credit: @AgenticEdge-CA
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d hd P Q hP a
  have hEval : Tendsto (fun n => (P n).val.starProjection a) atTop
      (𝓝 (Q.val.starProjection a)) :=
    (ContinuousLinearMap.apply ℂ W a).continuous.continuousAt.tendsto.comp hP
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => ?_, ?_⟩
    · change (P n).val.starProjection a ∈ (P n).val
      rw [Submodule.starProjection_apply]
      exact ((P n).val.orthogonalProjectionOnto a).property
    · rwa [Submodule.starProjection_eq_self_iff.mpr ha] at hEval
  · rintro ⟨x, hx, hxlim⟩
    have hdist : Tendsto (fun n => dist ((P n).val.starProjection a) (x n))
        atTop (𝓝 0) := by
      have hbound (n : ℕ) : dist ((P n).val.starProjection a) (x n) ≤ dist a (x n) := by
        have hfix := Submodule.starProjection_eq_self_iff.mpr (hx n)
        calc
          dist ((P n).val.starProjection a) (x n) =
              ‖(P n).val.starProjection (a - x n)‖ := by
            rw [map_sub, hfix, dist_eq_norm]
          _ ≤ dist a (x n) := by
            rw [dist_eq_norm]
            exact (P n).val.norm_starProjection_apply_le (a - x n)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := a)).dist hxlim)
        (fun _ => dist_nonneg) hbound
    have hlimit := hEval.dist hxlim
    have heq := tendsto_nhds_unique hlimit hdist
    exact Submodule.starProjection_eq_self_iff.mp (dist_eq_zero.mp heq)
