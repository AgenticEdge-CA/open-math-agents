import OMAStatements.S_mo_288993

open OMA.S_mo_288993

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold enumerate
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨ha, hca⟩, b, ⟨hab, hb, hcb⟩, rfl, rfl⟩
    have cross {v w : V} (hv : v ∈ a) (hw : w ∈ b) : v ≠ w ∧ ¬ G.Adj v w :=
      (Finset.mem_filter.mp (hab hw)).2 v hv
    refine ⟨ha, hb, hca, hcb, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro v hva hvb
      exact (cross hva hvb).1 rfl
    · intro v hv w hw
      exact (cross hv hw).2
  · rintro ⟨hs, ht, hcs, hct, hd, hc⟩
    refine ⟨s, ⟨hs, hcs⟩, t, ⟨?_, ht, hct⟩, rfl, rfl⟩
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro v hv
    refine ⟨?_, hc v hv w hw⟩
    rintro rfl
    exact Finset.disjoint_left.mp hd hv hw
