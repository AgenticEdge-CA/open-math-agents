import OMAStatements.S_mo_265125
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

private lemma natCast_zmod_ne_zero {n a : ℕ} (ha0 : 0 < a) (han : a < n + 1) :
    (a : ZMod (n + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt han, ZMod.val_zero] at hv
  omega

private lemma natCast_zmod_inj {n a b : ℕ} (ha : a < n + 1) (hb : b < n + 1)
    (h : (a : ZMod (n + 1)) = (b : ZMod (n + 1))) : a = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hv

private lemma natCast_zmod_ne_neg {n a b : ℕ} (h0 : 0 < a + b) (hlt : a + b < n + 1) :
    (a : ZMod (n + 1)) ≠ -(b : ZMod (n + 1)) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod (n + 1)) = 0 := by
    rw [Nat.cast_add, h, neg_add_cancel]
  exact natCast_zmod_ne_zero h0 hlt hsum

private lemma neg_half_zmod {n : ℕ} (hn : n % 2 = 1) :
    -(((n + 1) / 2 : ℕ) : ZMod (n + 1)) = (((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
  have hadd : (((n + 1) / 2 : ℕ) : ZMod (n + 1)) + (((n + 1) / 2 : ℕ) : ZMod (n + 1)) = 0 := by
    rw [← Nat.cast_add]
    have heq : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
    rw [heq, ZMod.natCast_self]
  exact (eq_neg_of_add_eq_zero_left hadd).symm

private def circDiffs (n r : ℕ) (S : Finset ℕ) : Finset (ZMod (n + 1)) :=
  let pos := S.image (fun d : ℕ => (d : ZMod (n + 1)))
  let neg := S.image (fun d : ℕ => -(d : ZMod (n + 1)))
  if r % 2 = 1 then insert (((n + 1) / 2 : ℕ) : ZMod (n + 1)) (pos ∪ neg) else pos ∪ neg

private lemma circDiffs_zero_notMem (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2)) :
    (0 : ZMod (n + 1)) ∉ circDiffs n r S := by
  unfold circDiffs
  have hmem_bounds : ∀ d ∈ S, 1 ≤ d ∧ d ≤ n / 2 := fun d hd => Finset.mem_Icc.mp (hS hd)
  have hpn : (0 : ZMod (n + 1)) ∉
      S.image (fun d : ℕ => (d : ZMod (n + 1))) ∪ S.image (fun d : ℕ => -(d : ZMod (n + 1))) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun d hd heq => ?_, fun d hd heq => ?_⟩
    · have ⟨h1, h2⟩ := hmem_bounds d hd
      exact natCast_zmod_ne_zero (by omega) (by omega) heq
    · have ⟨h1, h2⟩ := hmem_bounds d hd
      exact natCast_zmod_ne_zero (by omega) (by omega) (neg_eq_zero.mp heq)
  split_ifs with hr
  · simp only [Finset.mem_insert, not_or]
    refine ⟨?_, hpn⟩
    intro heq
    have hn : n % 2 = 1 := by omega
    exact natCast_zmod_ne_zero (by omega) (by omega) heq.symm
  · exact hpn

private lemma circDiffs_neg_mem (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (S : Finset ℕ) (z : ZMod (n + 1)) (hz : z ∈ circDiffs n r S) :
    -z ∈ circDiffs n r S := by
  unfold circDiffs at hz ⊢
  have hpn : ∀ w,
      w ∈ S.image (fun d : ℕ => (d : ZMod (n + 1))) ∪ S.image (fun d : ℕ => -(d : ZMod (n + 1))) →
      -w ∈ S.image (fun d : ℕ => (d : ZMod (n + 1))) ∪ S.image (fun d : ℕ => -(d : ZMod (n + 1))) := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_image] at hw ⊢
    rcases hw with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact Or.inr ⟨d, hd, rfl⟩
    · exact Or.inl ⟨d, hd, (neg_neg _).symm⟩
  split_ifs at hz ⊢ with hr
  · simp only [Finset.mem_insert] at hz ⊢
    rcases hz with rfl | hz
    · left
      exact neg_half_zmod (by omega)
    · right
      exact hpn z hz
  · exact hpn z hz

private lemma circDiffs_card (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2)) (hcard : S.card = r / 2) :
    (circDiffs n r S).card = r := by
  unfold circDiffs
  have hmem_bounds : ∀ d ∈ S, 1 ≤ d ∧ d ≤ n / 2 := fun d hd => Finset.mem_Icc.mp (hS hd)
  have hpos_card : (S.image (fun d : ℕ => (d : ZMod (n + 1)))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ⟨_, ha2⟩ := hmem_bounds a ha
    have ⟨_, hb2⟩ := hmem_bounds b hb
    exact natCast_zmod_inj (by omega) (by omega) hab
  have hneg_card : (S.image (fun d : ℕ => -(d : ZMod (n + 1)))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ⟨_, ha2⟩ := hmem_bounds a ha
    have ⟨_, hb2⟩ := hmem_bounds b hb
    exact natCast_zmod_inj (by omega) (by omega) (neg_inj.mp hab)
  have hdisj : Disjoint
      (S.image (fun d : ℕ => (d : ZMod (n + 1))))
      (S.image (fun d : ℕ => -(d : ZMod (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨a, ha, rfl⟩
    rcases hz2 with ⟨b, hb, hab⟩
    have ⟨ha1, ha2⟩ := hmem_bounds a ha
    have ⟨hb1, hb2⟩ := hmem_bounds b hb
    exact natCast_zmod_ne_neg (by omega) (by omega) hab.symm
  have hunion :
      (S.image (fun d : ℕ => (d : ZMod (n + 1))) ∪
        S.image (fun d : ℕ => -(d : ZMod (n + 1)))).card = 2 * (r / 2) := by
    rw [Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card, hcard]
    omega
  split_ifs with hr
  · have hn : n % 2 = 1 := by omega
    have hnotMem : (((n + 1) / 2 : ℕ) : ZMod (n + 1)) ∉
        S.image (fun d : ℕ => (d : ZMod (n + 1))) ∪
          S.image (fun d : ℕ => -(d : ZMod (n + 1))) := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨fun d hd heq => ?_, fun d hd heq => ?_⟩
      · have ⟨_, hd2⟩ := hmem_bounds d hd
        have := natCast_zmod_inj (by omega) (by omega) heq
        omega
      · have ⟨hd1, hd2⟩ := hmem_bounds d hd
        exact natCast_zmod_ne_neg (by omega) (by omega) heq.symm
    rw [Finset.card_insert_of_notMem hnotMem, hunion]
    omega
  · rw [hunion]
    omega

private def circGraph (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2)) : SimpleGraph (ZMod (n + 1)) where
  Adj x y := y - x ∈ circDiffs n r S
  symm := ⟨fun x y h => by
    have := circDiffs_neg_mem n r hpar S (y - x) h
    simpa [neg_sub] using this⟩
  loopless := ⟨fun x h => by
    rw [sub_self] at h
    exact circDiffs_zero_notMem n r hpar S hS h⟩

private lemma circGraph_neighborSet_ncard (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2)) (hcard : S.card = r / 2)
    (v : ZMod (n + 1)) :
    ((circGraph n r hpar S hS).neighborSet v).ncard = r := by
  have hset : (circGraph n r hpar S hS).neighborSet v =
      (((circDiffs n r S).image (fun z => v + z) : Finset (ZMod (n + 1))) : Set (ZMod (n + 1))) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hw
      exact ⟨w - v, hw, add_sub_cancel v w⟩
    · rintro ⟨z, hz, rfl⟩
      change (v + z) - v ∈ circDiffs n r S
      simpa using hz
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  exact circDiffs_card n r hpar S hS hcard

private lemma mem_of_natCast_mem_circDiffs (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2)
    (hm : (d : ZMod (n + 1)) ∈ circDiffs n r S) : d ∈ S := by
  unfold circDiffs at hm
  have hmem_bounds : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n / 2 := fun a ha => Finset.mem_Icc.mp (hS ha)
  have hpn : (d : ZMod (n + 1)) ∈
      S.image (fun a : ℕ => (a : ZMod (n + 1))) ∪ S.image (fun a : ℕ => -(a : ZMod (n + 1))) →
      d ∈ S := by
    intro h
    simp only [Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
    · have ⟨_, ha2⟩ := hmem_bounds a ha
      have hda := natCast_zmod_inj (by omega) (by omega) hae
      rwa [← hda]
    · have ⟨ha1, ha2⟩ := hmem_bounds a ha
      exact False.elim (natCast_zmod_ne_neg (by omega) (by omega) hae.symm)
  split_ifs at hm with hr
  · simp only [Finset.mem_insert] at hm
    rcases hm with heq | hm
    · have hn : n % 2 = 1 := by omega
      have hdeq := natCast_zmod_inj (by omega) (by omega) heq
      omega
    · exact hpn hm
  · exact hpn hm

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  by_cases hpar : r % 2 = 1 ∧ n % 2 = 0
  · rw [if_pos hpar]
    exact Nat.zero_le _
  · rw [if_neg hpar]
    let T : Finset (Finset ℕ) := (Finset.Icc 1 (n / 2)).powersetCard (r / 2)
    have hcardT : Nat.card { S : Finset ℕ // S ∈ T } = (n / 2).choose (r / 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      simp [T, Finset.card_powersetCard]
    rw [← hcardT]
    have : Finite (SimpleGraph (ZMod (n + 1))) :=
      Finite.of_injective SimpleGraph.Adj (fun G H h => by
        cases G
        cases H
        simp only at h
        subst h
        rfl)
    have : Finite (OMA.S_mo_265125.RegularGraphs n r) := Subtype.finite
    let f : { S : Finset ℕ // S ∈ T } → OMA.S_mo_265125.RegularGraphs n r := fun S =>
      let hmem := Finset.mem_powersetCard.mp S.2
      ⟨circGraph n r hpar S.1 hmem.1, fun v => circGraph_neighborSet_ncard n r hpar S.1 hmem.1 hmem.2 v⟩
    apply Nat.card_le_card_of_injective f
    intro S₁ S₂ hf
    have hG : circGraph n r hpar S₁.1 (Finset.mem_powersetCard.mp S₁.2).1 =
        circGraph n r hpar S₂.1 (Finset.mem_powersetCard.mp S₂.2).1 :=
      congrArg Subtype.val hf
    apply Subtype.ext
    ext d
    have hS₁ := (Finset.mem_powersetCard.mp S₁.2).1
    have hS₂ := (Finset.mem_powersetCard.mp S₂.2).1
    constructor
    · intro hd
      have ⟨hd1, hd2⟩ := Finset.mem_Icc.mp (hS₁ hd)
      have hadj1 : (circGraph n r hpar S₁.1 hS₁).Adj 0 (d : ZMod (n + 1)) := by
        change (d : ZMod (n + 1)) - 0 ∈ circDiffs n r S₁.1
        rw [sub_zero]
        unfold circDiffs
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)
      rw [hG] at hadj1
      have hm : (d : ZMod (n + 1)) ∈ circDiffs n r S₂.1 := by
        simpa [circGraph] using hadj1
      exact mem_of_natCast_mem_circDiffs n r hpar S₂.1 hS₂ hd1 hd2 hm
    · intro hd
      have ⟨hd1, hd2⟩ := Finset.mem_Icc.mp (hS₂ hd)
      have hadj2 : (circGraph n r hpar S₂.1 hS₂).Adj 0 (d : ZMod (n + 1)) := by
        change (d : ZMod (n + 1)) - 0 ∈ circDiffs n r S₂.1
        rw [sub_zero]
        unfold circDiffs
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)
      rw [← hG] at hadj2
      have hm : (d : ZMod (n + 1)) ∈ circDiffs n r S₁.1 := by
        simpa [circGraph] using hadj2
      exact mem_of_natCast_mem_circDiffs n r hpar S₁.1 hS₁ hd1 hd2 hm
