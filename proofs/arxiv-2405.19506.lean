import OMAStatements.S_arxiv_2405_19506

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  classical
  intro p hp W _ _ G
  let x : W := Classical.choice ‹Nonempty W›
  have syl : (∃ n : ℕ, Nat.card W = p ^ n) → MulAction.IsPretransitive G W →
      ∀ P : Sylow p G, MulAction.IsPretransitive (P : Subgroup G) W := by
    rintro ⟨n, hn⟩ hG P
    let S : Subgroup G := P
    let T := MulAction.stabilizer S x
    have hle : T.map S.subtype ≤ MulAction.stabilizer G x := by
      rintro _ ⟨g, hg, rfl⟩
      exact hg
    have hd := Subgroup.index_dvd_of_le hle
    rw [Subgroup.index_map_subtype, MulAction.index_stabilizer_of_transitive, hn] at hd
    have hc : Nat.Coprime (p ^ n) S.index :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (P.not_dvd_index)).pow_left n
    have hor : p ^ n ∣ T.index := hc.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hd)
    change p ^ n ∣ (MulAction.stabilizer S x).index at hor
    rw [MulAction.index_stabilizer] at hor
    apply (MulAction.isPretransitive_iff_orbit_eq_univ x).2
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, hn]
    letI : Nonempty (MulAction.orbit S x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
    exact Nat.le_of_dvd Nat.card_pos hor
  refine ⟨⟨?_, ?_⟩, syl⟩
  · rintro ⟨H, hH, ht⟩
    have ho := hH.card_orbit x
    rw [MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ] at ho
    refine ⟨ho, ⟨?_⟩⟩
    intro a b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H a b
    exact ⟨g.val, hg⟩
  · rintro ⟨hn, ht⟩
    let P : Sylow p G := Classical.choice inferInstance
    exact ⟨P, P.isPGroup', syl hn ht P⟩

