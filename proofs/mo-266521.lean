import OMAStatements.S_mo_266521

-- Problem: Is recognizing if a Latin square is isotopic to its transpose more efficient than computing its symmetry group?
-- Upstream: formal-conjectures statements/mo-266521.lean:0 (declaration OMA.S_mo_266521.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩, ?_⟩
  exact ⟨Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => mul_inv_rev a b⟩
