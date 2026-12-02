import OMAStatements.S_mo_72411

open OMA.S_mo_72411

private theorem neighbours_cliqueFree {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    (k : ℕ) (s : Finset V) (hv : v ∉ s) (hadj : ∀ w ∈ s, G.Adj v w)
    (hfree : ∀ t : Finset V, t ⊆ s → ¬G.IsNClique (k + 2) (insert v t)) :
    ∀ t : Finset V, t ⊆ s → ¬G.IsNClique (k + 1) t := by
  intro t ht hc
  have hvt : v ∉ t := fun h => hv (ht h)
  apply hfree t ht
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hvt, hc.card_eq]⟩
  rw [Finset.coe_insert, G.isClique_insert]
  exact ⟨hc.isClique, fun w hw _ => hadj w (ht hw)⟩

private theorem card_lt_choose_of_no_cliques {V : Type*} (G : SimpleGraph V)
    (i j : ℕ) (s : Finset V)
    (hr : ∀ t : Finset V, t ⊆ s → ¬G.IsNClique (i + 1) t)
    (hb : ∀ t : Finset V, t ⊆ s → ¬Gᶜ.IsNClique (j + 1) t) :
    s.card < (i + j).choose i := by
  classical
  induction i generalizing j s with
  | zero =>
      by_contra! h
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by simpa using h : 0 < s.card)
      exact hr {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
  | succ i ih =>
      induction j generalizing s with
      | zero =>
          by_contra! h
          have hs : 1 ≤ s.card := by simpa using h
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hs
          exact hb {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
      | succ j jh =>
          by_contra! h
          have hpos : 0 < (i.succ + j.succ).choose i.succ :=
            Nat.choose_pos (Nat.le_add_right _ _)
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos h)
          let r := (s.erase v).filter (G.Adj v)
          let b := (s.erase v).filter (fun w => ¬G.Adj v w)
          have hrsub : r ⊆ s := fun _ hw =>
            Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
          have hbsub : b ⊆ s := fun _ hw =>
            Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
          have hred := ih j.succ r
            (neighbours_cliqueFree G v i r
              (fun hw => Finset.notMem_erase v s (Finset.mem_filter.mp hw).1)
              (fun _ hw => (Finset.mem_filter.mp hw).2)
              (fun t ht => hr (insert v t) (Finset.insert_subset hv (ht.trans hrsub))))
            (fun t ht => hb t (ht.trans hrsub))
          have hblue := jh b
            (fun t ht => hr t (ht.trans hbsub))
            (neighbours_cliqueFree Gᶜ v j b
              (fun hw => Finset.notMem_erase v s (Finset.mem_filter.mp hw).1)
              (fun w hw => (G.compl_adj v w).mpr
                ⟨(Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1).symm,
                  (Finset.mem_filter.mp hw).2⟩)
              (fun t ht => hb (insert v t) (Finset.insert_subset hv (ht.trans hbsub))))
          have hsplit : r.card + b.card = s.card - 1 := by
            change ((s.erase v).filter (G.Adj v)).card +
              ((s.erase v).filter (fun w => ¬G.Adj v w)).card = s.card - 1
            rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
          have hpascal : (i.succ + j.succ).choose i.succ =
              (i + j.succ).choose i + (i.succ + j).choose i.succ := by
            rw [show i.succ + j.succ = (i + j.succ).succ by omega,
              Nat.choose_succ_succ, show i + j.succ = i.succ + j by omega]
          simp only [Nat.succ_eq_add_one] at hred hblue hpascal h
          omega

private theorem count_le_all (i j n : ℕ) : count i j n ≤ 2 ^ n.choose 2 := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hinj : Function.Injective (fun G : SimpleGraph (Fin n) =>
      (⟨G.edgeFinset, Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)⟩ :
        ↥E.powerset)) := by
    intro G H h
    exact SimpleGraph.edgeFinset_inj.mp (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, Finset.card_powerset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hcard
  exact (Set.ncard_le_card _).trans (by simpa only [Nat.card_eq_fintype_card] using hcard)

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  classical
  intro i j
  let R := (i + j).choose i
  have hz (n : ℕ) (hn : R ≤ n) : count i j n = 0 := by
    unfold count
    rw [Set.ncard_eq_zero]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro G hG
    obtain ⟨_, hr, _, hb⟩ := hG
    have h := card_lt_choose_of_no_cliques G i j Finset.univ
      (fun t _ => hr t) (fun t _ => hb t)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact (not_lt_of_ge hn) h
  refine ⟨hz, ?_⟩
  have hsum : (∑' n : ℕ, count i j (n + 1)) =
      ∑ n ∈ Finset.range (R - 1), count i j (n + 1) := by
    apply tsum_eq_sum
    intro n hn
    apply hz
    rw [Finset.mem_range] at hn
    omega
  rw [hsum]
  exact Finset.sum_le_sum (fun n _ => count_le_all i j (n + 1))
