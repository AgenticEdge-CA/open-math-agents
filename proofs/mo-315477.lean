import OMAStatements.S_mo_315477

-- Problem: Upper bound on the number of induced subgraphs of the square lattice with all degrees even
-- Upstream: formal-conjectures statements/mo-315477.lean:0 (declaration OMA.S_mo_315477.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_315477

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  let c : Grid m n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let a : Grid m n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let b : Grid m n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hca : c ≠ a := by
    intro h
    have h2 := congrArg (fun p : Grid m n => p.2.val) h
    simp [c, a] at h2
  have hcb : c ≠ b := by
    intro h
    have h1 := congrArg (fun p : Grid m n => p.1.val) h
    simp [c, b] at h1
  have hab : a ≠ b := by
    intro h
    have h1 := congrArg (fun p : Grid m n => p.1.val) h
    simp [a, b] at h1
  have hadj_c_iff : ∀ y : Grid m n, Adjacent c y ↔ y = a ∨ y = b := by
    rintro ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
    simp [Adjacent, c, a, b, Fin.ext_iff]
    omega
  let T : Finset (Grid m n) := {c, a, b}
  have hT_card : T.card = 3 := by
    simp [T, hca, hcb, hab]
  let R : Finset (Grid m n) := Finset.univ \ T
  have hR_card : R.card = (m + 2) * (n + 2) - 3 := by
    have hsub : T ⊆ (Finset.univ : Finset (Grid m n)) := Finset.subset_univ T
    have hadd : R.card + T.card = (Finset.univ : Finset (Grid m n)).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have huniv : (Finset.univ : Finset (Grid m n)).card = (m + 2) * (n + 2) := by
      simp [Grid]
    rw [hT_card, huniv] at hadd
    exact Nat.eq_sub_of_add_eq hadd
  let U : Finset (Finset (Grid m n)) := (Finset.univ : Finset (Grid m n)).powersetCard (k + 2)
  have hU_card : U.card = Nat.choose ((m + 2) * (n + 2)) (k + 2) := by
    simp [U, Grid]
  let f1 : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert a t)
  let f2 : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert b t)
  let B1 : Finset (Finset (Grid m n)) := (R.powersetCard k).image f1
  let B2 : Finset (Finset (Grid m n)) := (R.powersetCard k).image f2
  have hB1_sub : B1 ⊆ U := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finset.mem_powersetCard] at ht
    have hc_not : c ∉ t := fun h => by
      have := ht.1 h
      simp [R, T] at this
    have ha_not : a ∉ t := fun h => by
      have := ht.1 h
      simp [R, T] at this
    have hc_not' : c ∉ insert a t := by
      simp [hca, hc_not]
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    simp only [f1, Finset.card_insert_of_notMem hc_not', Finset.card_insert_of_notMem ha_not, ht.2]
  have hB2_sub : B2 ⊆ U := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finset.mem_powersetCard] at ht
    have hc_not : c ∉ t := fun h => by
      have := ht.1 h
      simp [R, T] at this
    have hb_not : b ∉ t := fun h => by
      have := ht.1 h
      simp [R, T] at this
    have hc_not' : c ∉ insert b t := by
      simp [hcb, hc_not]
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    simp only [f2, Finset.card_insert_of_notMem hc_not', Finset.card_insert_of_notMem hb_not, ht.2]
  have hB1_card : B1.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    have hinj : Set.InjOn f1 (R.powersetCard k : Set (Finset (Grid m n))) := by
      intro t1 ht1 t2 ht2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at ht1 ht2
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [f1, Finset.mem_insert] at hx
      have hc1 : c ∉ t1 := fun h => by have := ht1.1 h; simp [R, T] at this
      have ha1 : a ∉ t1 := fun h => by have := ht1.1 h; simp [R, T] at this
      have hc2 : c ∉ t2 := fun h => by have := ht2.1 h; simp [R, T] at this
      have ha2 : a ∉ t2 := fun h => by have := ht2.1 h; simp [R, T] at this
      constructor
      · intro h1
        have hxc : x ≠ c := fun h => hc1 (h ▸ h1)
        have hxa : x ≠ a := fun h => ha1 (h ▸ h1)
        rcases hx.mp (Or.inr (Or.inr h1)) with rfl | rfl | h2
        · exact absurd rfl hxc
        · exact absurd rfl hxa
        · exact h2
      · intro h2
        have hxc : x ≠ c := fun h => hc2 (h ▸ h2)
        have hxa : x ≠ a := fun h => ha2 (h ▸ h2)
        rcases hx.mpr (Or.inr (Or.inr h2)) with rfl | rfl | h1
        · exact absurd rfl hxc
        · exact absurd rfl hxa
        · exact h1
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hR_card]
  have hB2_card : B2.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    have hinj : Set.InjOn f2 (R.powersetCard k : Set (Finset (Grid m n))) := by
      intro t1 ht1 t2 ht2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at ht1 ht2
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [f2, Finset.mem_insert] at hx
      have hc1 : c ∉ t1 := fun h => by have := ht1.1 h; simp [R, T] at this
      have hb1 : b ∉ t1 := fun h => by have := ht1.1 h; simp [R, T] at this
      have hc2 : c ∉ t2 := fun h => by have := ht2.1 h; simp [R, T] at this
      have hb2 : b ∉ t2 := fun h => by have := ht2.1 h; simp [R, T] at this
      constructor
      · intro h1
        have hxc : x ≠ c := fun h => hc1 (h ▸ h1)
        have hxb : x ≠ b := fun h => hb1 (h ▸ h1)
        rcases hx.mp (Or.inr (Or.inr h1)) with rfl | rfl | h2
        · exact absurd rfl hxc
        · exact absurd rfl hxb
        · exact h2
      · intro h2
        have hxc : x ≠ c := fun h => hc2 (h ▸ h2)
        have hxb : x ≠ b := fun h => hb2 (h ▸ h2)
        rcases hx.mpr (Or.inr (Or.inr h2)) with rfl | rfl | h1
        · exact absurd rfl hxc
        · exact absurd rfl hxb
        · exact h1
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hR_card]
  have hdisj_B1_B2 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨t2, ht2, heq⟩
    rw [Finset.mem_powersetCard] at ht1
    have hb_in : b ∈ f1 t1 := by
      rw [← heq]
      simp [f2]
    simp only [f1, Finset.mem_insert] at hb_in
    rcases hb_in with h1 | h2 | h3
    · exact hcb h1.symm
    · exact hab h2.symm
    · have := ht1.1 h3
      simp [R, T] at this
  have heven_sub : evenSubsets m n (k + 2) ⊆ U := by
    intro s hs
    unfold evenSubsets at hs
    exact (Finset.mem_filter.mp hs).1
  have hdisj_E_B1 : Disjoint (evenSubsets m n (k + 2)) B1 := by
    rw [Finset.disjoint_left]
    intro s hsE hs1
    rcases Finset.mem_image.mp hs1 with ⟨t, ht, rfl⟩
    rw [Finset.mem_powersetCard] at ht
    unfold evenSubsets at hsE
    have hce := (Finset.mem_filter.mp hsE).2 c (by simp [f1])
    have hfilt : ∀ [DecidablePred (Adjacent c)], (f1 t).filter (Adjacent c) = {a} := by
      intro _
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, hadj_c_iff]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · rfl
        · simp only [f1, Finset.mem_insert] at hy
          rcases hy with h1 | h2 | h3
          · exact absurd h1.symm hcb
          · exact absurd h2.symm hab
          · have := ht.1 h3
            simp [R, T] at this
      · rintro rfl
        exact ⟨by simp [f1], Or.inl rfl⟩
    rw [hfilt] at hce
    simp at hce
  have hdisj_E_B2 : Disjoint (evenSubsets m n (k + 2)) B2 := by
    rw [Finset.disjoint_left]
    intro s hsE hs2
    rcases Finset.mem_image.mp hs2 with ⟨t, ht, rfl⟩
    rw [Finset.mem_powersetCard] at ht
    unfold evenSubsets at hsE
    have hce := (Finset.mem_filter.mp hsE).2 c (by simp [f2])
    have hfilt : ∀ [DecidablePred (Adjacent c)], (f2 t).filter (Adjacent c) = {b} := by
      intro _
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, hadj_c_iff]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · simp only [f2, Finset.mem_insert] at hy
          rcases hy with h1 | h2 | h3
          · exact absurd h1.symm hca
          · exact absurd h2 hab
          · have := ht.1 h3
            simp [R, T] at this
        · rfl
      · rintro rfl
        exact ⟨by simp [f2], Or.inr rfl⟩
    rw [hfilt] at hce
    simp at hce
  have hunion_sub : evenSubsets m n (k + 2) ∪ (B1 ∪ B2) ⊆ U := by
    exact Finset.union_subset heven_sub (Finset.union_subset hB1_sub hB2_sub)
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_E_B1, hdisj_E_B2⟩)] at hcard_le
  rw [Finset.card_union_of_disjoint hdisj_B1_B2] at hcard_le
  rw [hB1_card, hB2_card, hU_card] at hcard_le
  omega
