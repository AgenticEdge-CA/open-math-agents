import OMAStatements.S_mo_79198

open SimpleGraph OMA.S_mo_79198
open scoped BigOperators

private lemma stretch_dist_of_extra_edge {V : Type} {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.Connected) {u v : V}
    (huv : G.Adj u v) (hnt : ¬ T.Adj u v) : G.girth - 1 ≤ T.dist u v := by
  obtain ⟨p, hp, hlen⟩ := hT.exists_path_of_dist u v
  have hcycle : (Walk.cons huv.symm (p.mapLe hTG)).IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).2
    refine ⟨(Walk.isPath_mapLe hTG).2 hp, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro he
    have hrev : T.Adj v u := p.edges_subset_edgeSet he
    exact hnt hrev.symm
  have h := girth_le_length hcycle
  simp only [Walk.length_cons, Walk.length_mapLe] at h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let stretches : Set ℕ := {s | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
    s = ∑ e ∈ G.edgeFinset, edgeDistance T e}
  have hne : stretches.Nonempty := by
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hTG, hT, rfl⟩
  change _ ≤ sInf stretches
  have hmin := Nat.sInf_mem hne
  obtain ⟨T, hTG, hT, hval⟩ := hmin
  rw [hval]
  letI : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_subset_edgeFinset.mpr hTG
  have hcardT : T.edgeFinset.card = Fintype.card V - 1 := by
    have h := hT.card_edgeFinset
    omega
  have hcardG : Nat.card G.edgeSet = G.edgeFinset.card :=
    Nat.card_eq_fintype_card.trans (card_edgeSet (G := G))
  have hone (e : Sym2 V) (he : e ∈ T.edgeFinset) : edgeDistance T e = 1 := by
    revert he
    refine Sym2.inductionOn e ?_
    intro u v he
    exact dist_eq_one_iff_adj.mpr (mem_edgeFinset.mp he)
  have hrest (e : Sym2 V) (he : e ∈ G.edgeFinset \ T.edgeFinset) :
      G.girth - 1 ≤ edgeDistance T e := by
    revert he
    refine Sym2.inductionOn e ?_
    intro u v he
    obtain ⟨hmem, hextra⟩ := Finset.mem_sdiff.mp he
    exact stretch_dist_of_extra_edge hTG hT.connected (mem_edgeFinset.mp hmem)
      (fun h => hextra (mem_edgeFinset.mpr h))
  rw [← Finset.sum_sdiff hsub (f := edgeDistance T)]
  have hsumT : (∑ e ∈ T.edgeFinset, edgeDistance T e) = T.edgeFinset.card := by
    rw [Finset.sum_congr rfl hone]
    simp
  have hsumRest :
      (G.girth - 1) * (G.edgeFinset \ T.edgeFinset).card ≤
        ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
    calc
      _ = ∑ _e ∈ G.edgeFinset \ T.edgeFinset, (G.girth - 1) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun e he => hrest e he
  rw [Finset.card_sdiff_of_subset hsub, hcardT] at hsumRest
  rw [hsumT, hcardT, hcardG]
  omega
