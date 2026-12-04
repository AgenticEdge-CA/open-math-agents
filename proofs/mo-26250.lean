import OMAStatements.S_mo_26250

-- Problem: How to determine kernels of maps between algebraic K_1-groups
-- Upstream: formal-conjectures statements/mo-26250.lean:0 (declaration OMA.S_mo_26250.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  have h1 : a ^ 2 = (t * a * t⁻¹)⁻¹ * a := by
    rw [h, inv_inv, pow_two]
  refine ⟨h1, ?_⟩
  have h2 : φ (t * a * t⁻¹) = φ a := by
    rw [map_mul, map_mul, map_inv, mul_comm (φ t) (φ a), mul_inv_cancel_right]
  have h3 : φ a = (φ a)⁻¹ := by
    rw [← map_inv, ← h, h2]
  rw [map_pow, pow_two]
  calc φ a * φ a = (φ a)⁻¹ * φ a := by rw [← h3]
    _ = 1 := inv_mul_cancel _
