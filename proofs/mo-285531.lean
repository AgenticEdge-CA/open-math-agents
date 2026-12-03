import OMAStatements.S_mo_285531

-- Problem: Nonautonomous wave equation of memory type
-- Upstream: formal-conjectures statements/mo-285531.lean:0 (declaration OMA.S_mo_285531.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have h : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    have h1 : deriv (u s) = fun x => (2 * s) * x := by
      funext x
      simp [u, mul_comm, mul_left_comm]
    rw [h1]
    have hd2 : HasDerivAt (fun y : ℝ => (2 * s) * y) (2 * s) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * s)
    exact hd2.deriv
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
