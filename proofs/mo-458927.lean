import OMAStatements.S_mo_458927

open OMA.S_mo_458927

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, hzero, hbound⟩
  let velocities : ℝ → ℝ → Set ℝ := fun _ _ => {0, 1}
  let initial : Set ℝ := {0}
  have stationary : Solves velocities initial (fun _ => 0) := by
    refine ⟨by simp [initial], ?_⟩
    intro t _
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    exact ⟨h.differentiableAt, by simp [velocities, h.deriv]⟩
  have moving : Solves velocities initial (fun t => t) := by
    refine ⟨by simp [initial], ?_⟩
    intro t _
    have h : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    exact ⟨h.differentiableAt, by simp [velocities, h.deriv]⟩
  have h := hbound velocities velocities initial initial (fun _ => 0) (fun t => t)
    stationary moving 1 0 zero_le_one le_rfl (fun _ _ => by simp)
  change dist (0 : ℝ) 1 ≤ bound 1 0 (Metric.hausdorffDist initial initial) (dist (0 : ℝ) 0) at h
  rw [Metric.hausdorffDist_self_zero, dist_self, hzero 1 zero_le_one] at h
  exact (not_le_of_gt (dist_pos.mpr zero_ne_one)) h
