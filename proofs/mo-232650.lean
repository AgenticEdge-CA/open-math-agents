import OMAStatements.S_mo_232650

open Set
open scoped Topology
open OMA.S_mo_232650

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have hpunctured : Dense ({(0 : ℂ)}ᶜ : Set ℂ) := dense_compl_singleton 0
  have hdense : Dense S := (hpunctured.prod (dense_univ (X := ℂ))).mono (by
    intro p hp
    exact Or.inl (fun heq => hp.1 (mem_singleton_iff.mpr heq)))
  have horigin : ((0, 0) : ℂ × ℂ) ∈ S := Or.inr rfl
  have hnotNhds : S ∉ 𝓝 ((0, 0) : ℂ × ℂ) := by
    intro hS
    have hv : Continuous (fun z : ℂ => ((0 : ℂ), z)) :=
      continuous_const.prodMk continuous_id
    have hz : ({(0 : ℂ)} : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
      simpa [S, preimage, mem_singleton_iff] using hv.continuousAt (x := (0 : ℂ)) hS
    obtain ⟨U, hU, hUopen, hzero⟩ := mem_nhds_iff.mp hz
    have hsingleton : U = ({(0 : ℂ)} : Set ℂ) :=
      Subset.antisymm hU (singleton_subset_iff.mpr hzero)
    rw [hsingleton] at hUopen
    exact (dense_compl_singleton_iff_not_open.mp hpunctured) hUopen
  constructor
  · rintro ⟨U, Z, hU, hZ, heq⟩
    have hSZ : S ⊆ Z := heq ▸ inter_subset_right
    have hZall : Z = univ := by
      rw [← hZ.closure_eq]
      exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hSZ)
    rw [hZall, inter_univ] at heq
    exact hnotNhds (heq ▸ hU.mem_nhds (heq ▸ horigin))
  · intro hloc
    let : LocallyCompactSpace S := hloc
    let o : S := ⟨(0, 0), horigin⟩
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds o
    obtain ⟨V, hV, hVK⟩ := (mem_nhds_subtype S o K).mp hKn
    obtain ⟨U, hUV, hU, hoU⟩ := mem_nhds_iff.mp hV
    have hclosed : IsClosed (Subtype.val '' K : Set (ℂ × ℂ)) :=
      (hK.image continuous_subtype_val).isClosed
    have hUK : U ∩ S ⊆ Subtype.val '' K := by
      intro p hp
      exact ⟨⟨p, hp.2⟩, hVK (hUV hp.1), rfl⟩
    have hUS : U ⊆ S := by
      intro p hp
      have hmem := (closure_minimal hUK hclosed) (hdense.open_subset_closure_inter hU hp)
      obtain ⟨q, _, rfl⟩ := hmem
      exact q.property
    exact hnotNhds (Filter.mem_of_superset (hU.mem_nhds hoU) hUS)
