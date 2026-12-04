import OMAStatements.S_mo_441060

-- Problem: Niceness properties of quotient spaces by continuous equivalence relations
-- Upstream: formal-conjectures statements/mo-441060.lean:0 (declaration OMA.S_mo_441060.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_441060 in
theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have key : ∀ S : Set X, (Quotient.mk R) ⁻¹' ((Quotient.mk R) '' S) = hit R S := by
    intro S
    ext x
    simp only [Set.mem_preimage, Set.mem_image, hit, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, R.symm (Quotient.exact h)⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, Quotient.sound (R.symm h)⟩
  have hq : Topology.IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h U hU
    rw [← hq.isOpen_preimage, key]
    exact h U hU
  · intro h U hU
    rw [← key]
    exact (h U hU).preimage hq.continuous
  · intro h C hC
    rw [← hq.isClosed_preimage, key]
    exact h C hC
  · intro h C hC
    rw [← key]
    exact (h C hC).preimage hq.continuous
  · intro _ h
    refine ⟨fun q => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have h1 : IsClosed ((Quotient.mk R) '' {x}) := by
      rw [← hq.isClosed_preimage, key]
      exact h _ isClosed_singleton
    simpa using h1
