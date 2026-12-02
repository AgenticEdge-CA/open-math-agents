import OMAStatements.S_mo_265387
import Mathlib.Topology.MetricSpace.Bounded

-- Credit: @AgenticEdge-CA
theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hf
  ext x
  change f x = 0
  by_contra hx
  have himage : f '' (Set.univ : Set V) = (Set.univ : Set ℝ) := by
    apply Set.eq_univ_of_forall
    intro y
    refine ⟨(y / f x) • x, Set.mem_univ _, ?_⟩
    rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  have hbounded := hf Set.univ
  rw [himage] at hbounded
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbounded
  have hdist : dist (C + 1) 0 ≤ C :=
    Metric.mem_closedBall.mp (hC (Set.mem_univ (C + 1)))
  rw [Real.dist_eq, sub_zero] at hdist
  exact (not_lt_of_ge ((le_abs_self _).trans hdist)) (lt_add_of_pos_right C zero_lt_one)
