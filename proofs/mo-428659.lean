import OMAStatements.S_mo_428659

-- Problem: Invariant Spaces of Hypergraphs
-- Upstream: formal-conjectures statements/mo-428659.lean:0 (declaration OMA.S_mo_428659.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section OrderIsoQ

noncomputable def scaleAbove (p c d : ℚ) (hc : p < c) (hd : p < d) : ℚ ≃o ℚ where
  toFun x := if x ≤ p then x else p + ((d - p) / (c - p)) * (x - p)
  invFun y := if y ≤ p then y else p + ((c - p) / (d - p)) * (y - p)
  left_inv x := by
    by_cases hx : x ≤ p
    · simp [hx]
    · have hpx : p < x := lt_of_not_ge hx
      have hc' : (0 : ℚ) < c - p := sub_pos.mpr hc
      have hd' : (0 : ℚ) < d - p := sub_pos.mpr hd
      have hr : 0 < (d - p) / (c - p) := div_pos hd' hc'
      have hgt : p < p + ((d - p) / (c - p)) * (x - p) :=
        lt_add_of_pos_right p (mul_pos hr (sub_pos.mpr hpx))
      have hnot : ¬ p + ((d - p) / (c - p)) * (x - p) ≤ p := not_le.mpr hgt
      simp only [hx, hnot, ↓reduceIte]
      have hcn : c - p ≠ 0 := ne_of_gt hc'
      have hdn : d - p ≠ 0 := ne_of_gt hd'
      field_simp [hcn, hdn]
      ring
  right_inv y := by
    by_cases hy : y ≤ p
    · simp [hy]
    · have hpy : p < y := lt_of_not_ge hy
      have hc' : (0 : ℚ) < c - p := sub_pos.mpr hc
      have hd' : (0 : ℚ) < d - p := sub_pos.mpr hd
      have hr : 0 < (c - p) / (d - p) := div_pos hc' hd'
      have hgt : p < p + ((c - p) / (d - p)) * (y - p) :=
        lt_add_of_pos_right p (mul_pos hr (sub_pos.mpr hpy))
      have hnot : ¬ p + ((c - p) / (d - p)) * (y - p) ≤ p := not_le.mpr hgt
      simp only [hy, hnot, ↓reduceIte]
      have hcn : c - p ≠ 0 := ne_of_gt hc'
      have hdn : d - p ≠ 0 := ne_of_gt hd'
      field_simp [hcn, hdn]
      ring
  map_rel_iff' {x y} := by
    change (if x ≤ p then x else p + ((d - p) / (c - p)) * (x - p)) ≤
      (if y ≤ p then y else p + ((d - p) / (c - p)) * (y - p)) ↔ x ≤ y
    have hc' : (0 : ℚ) < c - p := sub_pos.mpr hc
    have hd' : (0 : ℚ) < d - p := sub_pos.mpr hd
    have hr : 0 < (d - p) / (c - p) := div_pos hd' hc'
    by_cases hx : x ≤ p <;> by_cases hy : y ≤ p
    · simp only [hx, hy, ↓reduceIte]
    · simp only [hx, hy, ↓reduceIte]
      have hpy : p < y := lt_of_not_ge hy
      have h1 : x < p + ((d - p) / (c - p)) * (y - p) :=
        lt_of_le_of_lt hx (lt_add_of_pos_right p (mul_pos hr (sub_pos.mpr hpy)))
      have h2 : x ≤ y := le_trans hx (le_of_lt hpy)
      exact ⟨fun _ => h2, fun _ => le_of_lt h1⟩
    · simp only [hx, hy, ↓reduceIte]
      have hpx : p < x := lt_of_not_ge hx
      have h1 : ¬ p + ((d - p) / (c - p)) * (x - p) ≤ y :=
        not_le.mpr (lt_of_le_of_lt hy (lt_add_of_pos_right p (mul_pos hr (sub_pos.mpr hpx))))
      have h2 : ¬ x ≤ y := not_le.mpr (lt_of_le_of_lt hy hpx)
      exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
    · simp only [hx, hy, ↓reduceIte]
      constructor
      · intro h
        have h1 : ((d - p) / (c - p)) * (x - p) ≤ ((d - p) / (c - p)) * (y - p) := by linarith
        have h2 : x - p ≤ y - p := (mul_le_mul_iff_right₀ hr).mp h1
        linarith
      · intro h
        have h1 : ((d - p) / (c - p)) * (x - p) ≤ ((d - p) / (c - p)) * (y - p) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right h p) (le_of_lt hr)
        linarith

lemma scaleAbove_of_le (p c d : ℚ) (hc : p < c) (hd : p < d) {x : ℚ} (hx : x ≤ p) :
    scaleAbove p c d hc hd x = x := by
  simp [scaleAbove, hx]

lemma scaleAbove_apply_self (p c d : ℚ) (hc : p < c) (hd : p < d) :
    scaleAbove p c d hc hd c = d := by
  have hnot : ¬ c ≤ p := not_le.mpr hc
  have hcn : c - p ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  change (if c ≤ p then c else p + ((d - p) / (c - p)) * (c - p)) = d
  rw [if_neg hnot]
  field_simp [hcn]
  ring

lemma exists_orderIso_map_fin : ∀ (m : ℕ) (a b : Fin m → ℚ),
    StrictMono a → StrictMono b → ∃ g : ℚ ≃o ℚ, ∀ i, g (a i) = b i
  | 0, _, _, _, _ => ⟨OrderIso.refl ℚ, fun i => Fin.elim0 i⟩
  | 1, a, b, _, _ => by
      refine ⟨⟨Equiv.addRight (b 0 - a 0), ?_⟩, ?_⟩
      · intro x y
        simp [Equiv.addRight]
      · intro i
        fin_cases i
        simp [Equiv.addRight]
  | n + 2, a, b, ha, hb => by
      have ha' : StrictMono (fun i : Fin (n + 1) => a i.castSucc) :=
        ha.comp Fin.strictMono_castSucc
      have hb' : StrictMono (fun i : Fin (n + 1) => b i.castSucc) :=
        hb.comp Fin.strictMono_castSucc
      obtain ⟨g₀, hg₀⟩ := exists_orderIso_map_fin (n + 1) _ _ ha' hb'
      let p : ℚ := b (Fin.last n).castSucc
      let c : ℚ := g₀ (a (Fin.last (n + 1)))
      let d : ℚ := b (Fin.last (n + 1))
      have hlt_last : (Fin.last n).castSucc < Fin.last (n + 1) := by
        simp [Fin.lt_def]
      have hpc : p < c := by
        dsimp [p, c]
        rw [← hg₀ (Fin.last n)]
        exact g₀.strictMono (ha hlt_last)
      have hpd : p < d := hb hlt_last
      let h := scaleAbove p c d hpc hpd
      refine ⟨g₀.trans h, fun i => ?_⟩
      by_cases hi : i = Fin.last (n + 1)
      · subst hi
        simp [h, c, d, scaleAbove_apply_self]
      · have hlt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
        let j : Fin (n + 1) := ⟨i.1, hlt⟩
        have hij : i = j.castSucc := Fin.ext rfl
        rw [hij]
        simp only [OrderIso.trans_apply, hg₀ j]
        apply scaleAbove_of_le
        exact hb.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))

end OrderIsoQ

section Spaces

def X_gen (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (k : ℕ) :
    Submodule (ZMod 2) (Finset ℚ →₀ A) :=
  Finsupp.supported A (ZMod 2) {s | s.card = k}

noncomputable def act_gen (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (g : ℚ ≃o ℚ) : (Finset ℚ →₀ A) →ₗ[ZMod 2] (Finset ℚ →₀ A) :=
  Finsupp.lmapDomain A (ZMod 2) (fun s => Finset.map g.toEmbedding s)

noncomputable def eraseNth (n : ℕ) (s : Finset ℚ) (i : Fin (n + 1)) : Finset ℚ :=
  if h : s.card = n + 1 then s.erase (s.orderEmbOfFin h i) else ∅

noncomputable def piSingleLM (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    {ι : Type} [DecidableEq ι] (i : ι) : A →ₗ[ZMod 2] (ι → A) where
  toFun a := Pi.single i a
  map_add' a b := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  map_smul' r a := by
    ext j
    by_cases hj : j = i <;> simp [hj]

noncomputable def partialMap (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ) :
    (Finset ℚ →₀ A) →ₗ[ZMod 2] (Finset ℚ →₀ (Fin (n + 1) → A)) :=
  Finsupp.lsum (ZMod 2) fun s =>
    ∑ i : Fin (n + 1), (Finsupp.lsingle (eraseNth n s i)).comp (piSingleLM A i)

lemma zmod2_add_self {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (a : A) :
    a + a = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  have h2 : ((1 : ZMod 2) + 1) • a = (0 : ZMod 2) • a := by rw [h1]
  simpa [add_smul] using h2

lemma eq_of_add_eq_zero {A : Type} [AddCommGroup A] [Module (ZMod 2) A] {a b : A}
    (h : a + b = 0) : a = b := by
  have h1 : a + b + b = 0 + b := congrArg (· + b) h
  rwa [add_assoc, zmod2_add_self, add_zero, zero_add] at h1

lemma mem_X_gen_iff {A : Type} [AddCommGroup A] [Module (ZMod 2) A] {k : ℕ}
    {f : Finset ℚ →₀ A} :
    f ∈ X_gen A k ↔ ∀ s ∈ f.support, s.card = k :=
  Finsupp.mem_supported (ZMod 2) _

lemma act_gen_mem_X_gen {A : Type} [AddCommGroup A] [Module (ZMod 2) A] {k : ℕ}
    (g : ℚ ≃o ℚ) {f : Finset ℚ →₀ A} (hf : f ∈ X_gen A k) :
    act_gen A g f ∈ X_gen A k := by
  rw [mem_X_gen_iff] at hf ⊢
  intro t ht
  have ht' : t ∈ Finset.image (fun s => Finset.map g.toEmbedding s) f.support :=
    Finsupp.mapDomain_support ht
  rcases Finset.mem_image.mp ht' with ⟨s, hs, rfl⟩
  simpa using hf s hs

lemma act_gen_apply_eq {A : Type} [AddCommGroup A] [Module (ZMod 2) A]
    (g : ℚ ≃o ℚ) (f : Finset ℚ →₀ A) (t : Finset ℚ) :
    act_gen A g f t = f (t.map g.symm.toEmbedding) := by
  have hinj : Function.Injective (fun s : Finset ℚ => s.map g.toEmbedding) :=
    Finset.map_injective g.toEmbedding
  have hinv : (t.map g.symm.toEmbedding).map g.toEmbedding = t := by
    ext x
    simp
  conv_lhs => rw [← hinv]
  change Finsupp.mapDomain (fun s : Finset ℚ => s.map g.toEmbedding) f
    ((t.map g.symm.toEmbedding).map g.toEmbedding) = f (t.map g.symm.toEmbedding)
  exact Finsupp.mapDomain_apply hinj f (t.map g.symm.toEmbedding)

lemma act_gen_single {A : Type} [AddCommGroup A] [Module (ZMod 2) A]
    (g : ℚ ≃o ℚ) (s : Finset ℚ) (c : A) :
    act_gen A g (Finsupp.single s c) = Finsupp.single (s.map g.toEmbedding) c := by
  change Finsupp.mapDomain (fun s : Finset ℚ => s.map g.toEmbedding) (Finsupp.single s c) = _
  exact Finsupp.mapDomain_single

lemma strictMono_eq_of_range_eq : ∀ (k : ℕ) (f₁ f₂ : Fin k → ℚ),
    StrictMono f₁ → StrictMono f₂ →
    (∀ x, (∃ i, f₁ i = x) ↔ (∃ i, f₂ i = x)) → f₁ = f₂
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, f₁, f₂, h₁, h₂, hr => by
      have h0 : f₁ 0 = f₂ 0 := by
        obtain ⟨j₂, hj₂⟩ := (hr (f₁ 0)).mp ⟨0, rfl⟩
        obtain ⟨j₁, hj₁⟩ := (hr (f₂ 0)).mpr ⟨0, rfl⟩
        have le1 : f₂ 0 ≤ f₁ 0 := by rw [← hj₂]; exact h₂.monotone (Fin.zero_le j₂)
        have le2 : f₁ 0 ≤ f₂ 0 := by rw [← hj₁]; exact h₁.monotone (Fin.zero_le j₁)
        exact le_antisymm le2 le1
      have hsucc : (fun i : Fin k => f₁ i.succ) = (fun i : Fin k => f₂ i.succ) := by
        apply strictMono_eq_of_range_eq k _ _ (h₁.comp (Fin.strictMono_succ))
          (h₂.comp (Fin.strictMono_succ))
        intro x
        constructor
        · rintro ⟨i, rfl⟩
          have hxne : f₁ i.succ ≠ f₁ 0 := ne_of_gt (h₁ (Fin.succ_pos i))
          obtain ⟨j, hj⟩ := (hr (f₁ i.succ)).mp ⟨i.succ, rfl⟩
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact False.elim (hxne (hj.symm.trans h0.symm))
          · exact ⟨j', hj⟩
        · rintro ⟨i, rfl⟩
          have hxne : f₂ i.succ ≠ f₂ 0 := ne_of_gt (h₂ (Fin.succ_pos i))
          obtain ⟨j, hj⟩ := (hr (f₂ i.succ)).mpr ⟨i.succ, rfl⟩
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact False.elim (hxne (hj.symm.trans h0))
          · exact ⟨j', hj⟩
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact h0
      · exact congrFun hsucc j

lemma mem_iff_exists_orderEmbOfFin {k : ℕ} (s : Finset ℚ) (h : s.card = k) (x : ℚ) :
    (∃ i : Fin k, s.orderEmbOfFin h i = x) ↔ x ∈ s := by
  have himg : Finset.univ.image (s.orderEmbOfFin h) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem s h i
    · rw [Finset.card_image_of_injective _ (s.orderEmbOfFin h).injective, Finset.card_univ,
        Fintype.card_fin, h]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem s h i
  · intro hx
    rw [← himg] at hx
    simpa using Finset.mem_image.mp hx

lemma orderEmbOfFin_map {k : ℕ} (g : ℚ ≃o ℚ) (s : Finset ℚ) (h : s.card = k)
    (h' : (s.map g.toEmbedding).card = k) (i : Fin k) :
    (s.map g.toEmbedding).orderEmbOfFin h' i = g (s.orderEmbOfFin h i) := by
  have hfun : (fun j : Fin k => (s.map g.toEmbedding).orderEmbOfFin h' j) =
      (fun j : Fin k => g (s.orderEmbOfFin h j)) := by
    apply strictMono_eq_of_range_eq k _ _ ((s.map g.toEmbedding).orderEmbOfFin h').strictMono
      (g.strictMono.comp (s.orderEmbOfFin h).strictMono)
    intro x
    rw [mem_iff_exists_orderEmbOfFin]
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := (mem_iff_exists_orderEmbOfFin s h y).mpr hy
      exact ⟨j, congrArg g hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨s.orderEmbOfFin h j, Finset.orderEmbOfFin_mem s h j, rfl⟩
  exact congrFun hfun i

lemma eraseNth_map (n : ℕ) (g : ℚ ≃o ℚ) (s : Finset ℚ) (i : Fin (n + 1)) :
    eraseNth n (s.map g.toEmbedding) i = (eraseNth n s i).map g.toEmbedding := by
  by_cases h : s.card = n + 1
  · have h' : (s.map g.toEmbedding).card = n + 1 := by simpa using h
    simp only [eraseNth, h, h', ↓reduceDIte]
    rw [orderEmbOfFin_map g s h h' i]
    ext y
    simp only [Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨hyne, ⟨x, hxs, rfl⟩⟩
      exact ⟨x, ⟨fun hxeq => hyne (congrArg g hxeq), hxs⟩, rfl⟩
    · rintro ⟨x, ⟨hxne, hxs⟩, rfl⟩
      exact ⟨fun hgeq => hxne (g.injective hgeq), ⟨x, hxs, rfl⟩⟩
  · simp [eraseNth, h]

lemma partialMap_apply (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (f : Finset ℚ →₀ A) (t : Finset ℚ) (i : Fin (n + 1)) :
    partialMap A n f t i = f.sum (fun s c => if eraseNth n s i = t then c else 0) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂]
      rw [Finsupp.sum_add_index']
      · intro s; simp
      · intro s c₁ c₂; split_ifs <;> simp
  | single s c =>
      simp only [partialMap, Finsupp.lsum_single, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        Finsupp.single_apply, Finset.sum_apply']
      rw [Finset.sum_eq_single i]
      · simp only [piSingleLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : eraseNth n s i = t <;> simp [h]
      · intro j _ hj
        split_ifs with h
        · simp [piSingleLM, hj.symm]
        · simp
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

lemma partialMap_mem_X_gen (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    {f : Finset ℚ →₀ A} (hf : f ∈ X_gen A (n + 1)) :
    partialMap A n f ∈ X_gen (Fin (n + 1) → A) n := by
  rw [mem_X_gen_iff] at hf ⊢
  intro t ht
  by_contra hne
  have hzero : partialMap A n f t = 0 := by
    ext i
    rw [partialMap_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro s hs
    have hcard : s.card = n + 1 := hf s hs
    have hcard_erase : (eraseNth n s i).card = n := by
      simp [eraseNth, hcard, Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hcard i)]
    split_ifs with heq
    · exact False.elim (hne (heq ▸ hcard_erase))
    · rfl
  exact (Finsupp.mem_support_iff.mp ht) hzero

lemma partialMap_act_gen (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (g : ℚ ≃o ℚ) (f : Finset ℚ →₀ A) :
    partialMap A n (act_gen A g f) = act_gen (Fin (n + 1) → A) g (partialMap A n f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
  | single s c =>
      ext t i
      rw [act_gen_single, act_gen_apply_eq, partialMap_apply, partialMap_apply]
      rw [Finsupp.sum_single_index]
      swap
      · split_ifs <;> rfl
      rw [Finsupp.sum_single_index]
      swap
      · split_ifs <;> rfl
      rw [eraseNth_map]
      have heq : (eraseNth n s i).map g.toEmbedding = t ↔
          eraseNth n s i = t.map g.symm.toEmbedding := by
        constructor
        · intro h
          rw [← h]
          ext x
          simp
        · intro h
          rw [h]
          ext x
          simp
      exact if_congr heq rfl rfl

lemma lmapDomain_insert_apply_of_notMem (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (q : ℚ) (h : Finset ℚ →₀ A) (hq : ∀ u ∈ h.support, q ∉ u) (t : Finset ℚ) :
    Finsupp.lmapDomain A (ZMod 2) (insert q) h t = if q ∈ t then h (t.erase q) else 0 := by
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  by_cases hqt : q ∈ t
  · rw [if_pos hqt]
    by_cases hmem : t.erase q ∈ h.support
    · rw [Finset.sum_eq_single (t.erase q)]
      · rw [Finsupp.single_apply, if_pos (Finset.insert_erase hqt)]
      · intro u hu hune
        rw [Finsupp.single_apply, if_neg]
        intro heq
        apply hune
        rw [← heq, Finset.erase_insert (hq u hu)]
      · intro hnot; exact False.elim (hnot hmem)
    · rw [Finsupp.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hmem
      rw [← heq, Finset.erase_insert (hq u hu)]
      exact hu
  · rw [if_neg hqt]
    apply Finset.sum_eq_zero
    intro u _
    rw [Finsupp.single_apply, if_neg]
    intro heq
    exact hqt (heq ▸ Finset.mem_insert_self q u)

end Spaces

section Boxes

def ValidBox (k : ℕ) (p : Fin k → ℚ × ℚ) : Prop :=
  (∀ i : Fin k, (p i).1 < (p i).2) ∧ (∀ i j : Fin k, i < j → (p i).2 < (p j).1)

def boxVerts {k : ℕ} (p : Fin k → ℚ × ℚ) : Finset ℚ :=
  Finset.univ.image (fun i => (p i).1) ∪ Finset.univ.image (fun i => (p i).2)

noncomputable def box (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    ∀ (k : ℕ), (Fin k → ℚ × ℚ) → A → (Finset ℚ →₀ A)
  | 0, _, c => Finsupp.single ∅ c
  | k + 1, p, c =>
      let tail : Fin k → ℚ × ℚ := fun i => p i.castSucc
      let ab := p (Fin.last k)
      Finsupp.lmapDomain A (ZMod 2) (insert ab.1) (box A k tail c) +
      Finsupp.lmapDomain A (ZMod 2) (insert ab.2) (box A k tail c)

lemma validBox_castSucc {k : ℕ} {p : Fin (k + 1) → ℚ × ℚ} (hp : ValidBox (k + 1) p) :
    ValidBox k (fun i => p i.castSucc) :=
  ⟨fun i => hp.1 i.castSucc, fun i j hij => hp.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

lemma box_support_prop (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    ∀ (k : ℕ) (p : Fin k → ℚ × ℚ) (c : A), ValidBox k p →
      ∀ s ∈ (box A k p c).support, s.card = k ∧ ∀ x ∈ s, x ∈ boxVerts p
  | 0, p, c, _, s, hs => by
      have hs0 : s = ∅ := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
      subst hs0
      simp
  | k + 1, p, c, hp, s, hs => by
      dsimp [box] at hs
      have hsub := Finset.mem_union.mp (Finsupp.support_add hs)
      have htail := validBox_castSucc hp
      rcases hsub with h1 | h2
      · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
        obtain ⟨ht_card, ht_vert⟩ := box_support_prop A k (fun i => p i.castSucc) c htail t ht
        subst hteq
        have hlt : ∀ x ∈ t, x < (p (Fin.last k)).1 := by
          intro x hx
          rcases Finset.mem_union.mp (ht_vert x hx) with hxv | hxv
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact lt_trans (hp.1 i.castSucc) (hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i))
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)
        have hnot : (p (Fin.last k)).1 ∉ t := fun hm => lt_irrefl _ (hlt _ hm)
        refine ⟨by simp [Finset.card_insert_of_notMem hnot, ht_card], fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · rcases Finset.mem_union.mp (ht_vert x hxt) with hxv | hxv
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.castSucc))
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.castSucc))
      · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h2)
        obtain ⟨ht_card, ht_vert⟩ := box_support_prop A k (fun i => p i.castSucc) c htail t ht
        subst hteq
        have hlt : ∀ x ∈ t, x < (p (Fin.last k)).2 := by
          intro x hx
          rcases Finset.mem_union.mp (ht_vert x hx) with hxv | hxv
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact lt_trans (hp.1 i.castSucc) (lt_trans (hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)) (hp.1 (Fin.last k)))
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact lt_trans (hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)) (hp.1 (Fin.last k))
        have hnot : (p (Fin.last k)).2 ∉ t := fun hm => lt_irrefl _ (hlt _ hm)
        refine ⟨by simp [Finset.card_insert_of_notMem hnot, ht_card], fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · rcases Finset.mem_union.mp (ht_vert x hxt) with hxv | hxv
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.castSucc))
          · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.castSucc))

lemma box_mem_X_gen (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (k : ℕ) (p : Fin k → ℚ × ℚ) (c : A) (hp : ValidBox k p) :
    box A k p c ∈ X_gen A k := by
  rw [mem_X_gen_iff]
  intro s hs
  exact (box_support_prop A k p c hp s hs).1

lemma act_gen_box (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (g : ℚ ≃o ℚ) :
    ∀ (k : ℕ) (p : Fin k → ℚ × ℚ) (c : A),
      act_gen A g (box A k p c) = box A k (fun i => (g (p i).1, g (p i).2)) c
  | 0, _, c => by
      simp only [box, act_gen_single, Finset.map_empty]
  | k + 1, p, c => by
      have h1 : ∀ (q : ℚ) (h : Finset ℚ →₀ A),
          act_gen A g (Finsupp.lmapDomain A (ZMod 2) (insert q) h) =
          Finsupp.lmapDomain A (ZMod 2) (insert (g q)) (act_gen A g h) := by
        intro q h
        induction h using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
        | single s a =>
            simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, act_gen_single,
              Finset.map_insert]
            rfl
      change act_gen A g
          (Finsupp.lmapDomain A (ZMod 2) (insert (p (Fin.last k)).1) (box A k (fun i => p i.castSucc) c) +
           Finsupp.lmapDomain A (ZMod 2) (insert (p (Fin.last k)).2) (box A k (fun i => p i.castSucc) c)) =
        Finsupp.lmapDomain A (ZMod 2) (insert (g (p (Fin.last k)).1))
            (box A k (fun i => (g (p i.castSucc).1, g (p i.castSucc).2)) c) +
          Finsupp.lmapDomain A (ZMod 2) (insert (g (p (Fin.last k)).2))
            (box A k (fun i => (g (p i.castSucc).1, g (p i.castSucc).2)) c)
      rw [map_add, h1, h1, act_gen_box A g k]

lemma orderEmbOfFin_last_of_max {n : ℕ} {s : Finset ℚ} (h : s.card = n + 1)
    {m : ℚ} (hm : m ∈ s) (hle : ∀ x ∈ s, x ≤ m) :
    s.orderEmbOfFin h (Fin.last n) = m := by
  have h1 : s.orderEmbOfFin h (Fin.last n) ≤ m := hle _ (Finset.orderEmbOfFin_mem s h _)
  obtain ⟨j, hj⟩ := (mem_iff_exists_orderEmbOfFin s h m).mpr hm
  have h2 : m ≤ s.orderEmbOfFin h (Fin.last n) := by
    rw [← hj]
    exact (s.orderEmbOfFin h).monotone (Fin.le_last j)
  exact le_antisymm h1 h2

lemma eraseNth_insert_gt {n : ℕ} {t : Finset ℚ} {a : ℚ}
    (ht : t.card = n + 1) (ha : ∀ x ∈ t, x < a) :
    eraseNth (n + 1) (insert a t) (Fin.last (n + 1)) = t ∧
    ∀ i : Fin (n + 1), eraseNth (n + 1) (insert a t) i.castSucc = insert a (eraseNth n t i) := by
  have hnot : a ∉ t := fun hm => lt_irrefl _ (ha a hm)
  have hcard : (insert a t).card = n + 2 := by simp [Finset.card_insert_of_notMem hnot, ht]
  have hlast : (insert a t).orderEmbOfFin hcard (Fin.last (n + 1)) = a := by
    apply orderEmbOfFin_last_of_max hcard (Finset.mem_insert_self a t)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact le_rfl
    · exact le_of_lt (ha x hxt)
  constructor
  · simp only [eraseNth, hcard, ↓reduceDIte, hlast, Finset.erase_insert hnot]
  · intro i
    have hfun : (fun j : Fin (n + 1) => (insert a t).orderEmbOfFin hcard j.castSucc) =
        (fun j : Fin (n + 1) => t.orderEmbOfFin ht j) := by
      apply strictMono_eq_of_range_eq (n + 1) _ _
        (((insert a t).orderEmbOfFin hcard).strictMono.comp Fin.strictMono_castSucc)
        (t.orderEmbOfFin ht).strictMono
      intro x
      rw [mem_iff_exists_orderEmbOfFin]
      constructor
      · rintro ⟨j, rfl⟩
        have hjlt : (insert a t).orderEmbOfFin hcard j.castSucc < a := by
          conv_rhs => rw [← hlast]
          exact ((insert a t).orderEmbOfFin hcard).strictMono (Fin.castSucc_lt_last j)
        have hjmem := Finset.orderEmbOfFin_mem (insert a t) hcard j.castSucc
        rcases Finset.mem_insert.mp hjmem with heq | hxt
        · rw [heq] at hjlt
          exact False.elim (lt_irrefl a hjlt)
        · exact hxt
      · intro hxt
        obtain ⟨k, hk⟩ := (mem_iff_exists_orderEmbOfFin (insert a t) hcard x).mpr
          (Finset.mem_insert_of_mem hxt)
        have hkne : k ≠ Fin.last (n + 1) := by
          intro heq
          rw [heq, hlast] at hk
          exact lt_irrefl a (hk ▸ ha x hxt)
        have hklt : k.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
          (fun h' => hkne (Fin.ext h'))
        exact ⟨⟨k.1, hklt⟩, hk⟩
    have heq_el : (insert a t).orderEmbOfFin hcard i.castSucc = t.orderEmbOfFin ht i :=
      congrFun hfun i
    have hne_a : t.orderEmbOfFin ht i ≠ a :=
      ne_of_lt (ha _ (Finset.orderEmbOfFin_mem t ht i))
    simp only [eraseNth, hcard, ht, ↓reduceDIte, heq_el, Finset.erase_insert_of_ne hne_a.symm]

lemma partialMap_insert_gt_last (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (n : ℕ) (h : Finset ℚ →₀ A) (a : ℚ)
    (hx : h ∈ X_gen A (n + 1)) (ha : ∀ t ∈ h.support, ∀ x ∈ t, x < a) (u : Finset ℚ) :
    partialMap A (n + 1) (Finsupp.lmapDomain A (ZMod 2) (insert a) h) u (Fin.last (n + 1)) =
      h u := by
  rw [mem_X_gen_iff] at hx
  induction h using Finsupp.induction with
  | zero => simp
  | single_add t c h' ht_not hc_ne ih =>
      have hmem_supp : t ∈ (Finsupp.single t c + h').support := by
        simp [Finsupp.mem_support_iff, Finsupp.notMem_support_iff.mp ht_not, hc_ne]
      have ht_card : t.card = n + 1 := hx t hmem_supp
      have hta : ∀ x ∈ t, x < a := ha t hmem_supp
      have hx' : h' ∈ X_gen A (n + 1) := by
        rw [mem_X_gen_iff]
        intro s hs
        apply hx s
        have hne : s ≠ t := fun hst => ht_not (hst ▸ hs)
        simp [Finsupp.mem_support_iff, hne, Finsupp.mem_support_iff.mp hs]
      have ha' : ∀ s ∈ h'.support, ∀ x ∈ s, x < a := by
        intro s hs
        apply ha s
        have hne : s ≠ t := fun hst => ht_not (hst ▸ hs)
        simp [Finsupp.mem_support_iff, hne, Finsupp.mem_support_iff.mp hs]
      rw [map_add, map_add, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
        ih hx' ha']
      congr 1
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, partialMap_apply]
      rw [Finsupp.sum_single_index (by simp)]
      rw [(eraseNth_insert_gt ht_card hta).1]
      simp [Finsupp.single_apply]

lemma partialMap_insert_gt_castSucc (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (n : ℕ) (h : Finset ℚ →₀ A) (a : ℚ)
    (hx : h ∈ X_gen A (n + 1)) (ha : ∀ t ∈ h.support, ∀ x ∈ t, x < a)
    (hker : partialMap A n h = 0) (u : Finset ℚ) (i : Fin (n + 1)) :
    partialMap A (n + 1) (Finsupp.lmapDomain A (ZMod 2) (insert a) h) u i.castSucc = 0 := by
  rw [mem_X_gen_iff] at hx
  have hsum : partialMap A (n + 1) (Finsupp.lmapDomain A (ZMod 2) (insert a) h) u i.castSucc =
      if a ∈ u then partialMap A n h (u.erase a) i else 0 := by
    clear hker
    induction h using Finsupp.induction with
    | zero => simp
    | single_add t c h' ht_not hc_ne ih =>
        have hmem_supp : t ∈ (Finsupp.single t c + h').support := by
          simp [Finsupp.mem_support_iff, Finsupp.notMem_support_iff.mp ht_not, hc_ne]
        have ht_card : t.card = n + 1 := hx t hmem_supp
        have hta : ∀ x ∈ t, x < a := ha t hmem_supp
        have hx' : h' ∈ X_gen A (n + 1) := by
          rw [mem_X_gen_iff]
          intro s hs
          apply hx s
          have hne : s ≠ t := fun hst => ht_not (hst ▸ hs)
          simp [Finsupp.mem_support_iff, hne, Finsupp.mem_support_iff.mp hs]
        have ha' : ∀ s ∈ h'.support, ∀ x ∈ s, x < a := by
          intro s hs
          apply ha s
          have hne : s ≠ t := fun hst => ht_not (hst ▸ hs)
          simp [Finsupp.mem_support_iff, hne, Finsupp.mem_support_iff.mp hs]
        rw [map_add, map_add, Finsupp.coe_add, Pi.add_apply, map_add, Finsupp.coe_add, Pi.add_apply,
          ih hx' ha']
        have hsing : partialMap A (n + 1) (Finsupp.lmapDomain A (ZMod 2) (insert a)
            (Finsupp.single t c)) u i.castSucc =
            if a ∈ u then partialMap A n (Finsupp.single t c) (u.erase a) i else 0 := by
          simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, partialMap_apply]
          rw [Finsupp.sum_single_index (by simp)]
          have hnot_er : a ∉ eraseNth n t i := by
            intro hm
            simp [eraseNth, ht_card] at hm
            exact lt_irrefl a (hta a hm.2)
          by_cases hau : a ∈ u
          · simp only [hau, ↓reduceIte]
            rw [Finsupp.sum_single_index (by simp), (eraseNth_insert_gt ht_card hta).2 i]
            have heq : insert a (eraseNth n t i) = u ↔ eraseNth n t i = u.erase a := by
              constructor
              · intro h1
                rw [← h1, Finset.erase_insert hnot_er]
              · intro h1
                rw [h1, Finset.insert_erase hau]
            exact if_congr heq rfl rfl
          · simp only [hau, ↓reduceIte]
            rw [(eraseNth_insert_gt ht_card hta).2 i]
            have hne : insert a (eraseNth n t i) ≠ u := fun h1 =>
              hau (h1 ▸ Finset.mem_insert_self a _)
            simp [hne]
        rw [hsing]
        split_ifs <;> simp
  rw [hsum, hker]
  simp

lemma partialMap_insert_pair_eq_zero (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (n : ℕ) (h : Finset ℚ →₀ A) (a b : ℚ)
    (hx : h ∈ X_gen A (n + 1))
    (ha : ∀ t ∈ h.support, ∀ x ∈ t, x < a)
    (hb : ∀ t ∈ h.support, ∀ x ∈ t, x < b)
    (hker : partialMap A n h = 0) :
    partialMap A (n + 1)
      (Finsupp.lmapDomain A (ZMod 2) (insert a) h +
       Finsupp.lmapDomain A (ZMod 2) (insert b) h) = 0 := by
  ext u i
  rw [map_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply]
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [partialMap_insert_gt_last A n h a hx ha u,
      partialMap_insert_gt_last A n h b hx hb u, zmod2_add_self, Finsupp.coe_zero, Pi.zero_apply,
      Pi.zero_apply]
  · have hlt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
    let j : Fin (n + 1) := ⟨i.1, hlt⟩
    have hij : i = j.castSucc := Fin.ext rfl
    rw [hij, partialMap_insert_gt_castSucc A n h a hx ha hker u j,
      partialMap_insert_gt_castSucc A n h b hx hb hker u j, add_zero,
      Finsupp.coe_zero, Pi.zero_apply, Pi.zero_apply]

lemma partialMap_box_eq_zero (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    ∀ (n : ℕ) (p : Fin (n + 1) → ℚ × ℚ) (c : A), ValidBox (n + 1) p →
      partialMap A n (box A (n + 1) p c) = 0
  | 0, p, c, _ => by
      ext u i
      fin_cases i
      dsimp [box]
      simp only [Finsupp.mapDomain_single, map_add, Finsupp.coe_add, Pi.add_apply,
        partialMap_apply]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have h1 : eraseNth 0 (insert (p 0).1 ∅) 0 = ∅ := by
        simp [eraseNth]
      have h2 : eraseNth 0 (insert (p 0).2 ∅) 0 = ∅ := by
        simp [eraseNth]
      rw [h1, h2]
      split_ifs
      · exact zmod2_add_self c
      · simp
  | n + 1, p, c, hp => by
      have htail := validBox_castSucc hp
      let tail : Fin (n + 1) → ℚ × ℚ := fun i => p i.castSucc
      have hbox_mem : box A (n + 1) tail c ∈ X_gen A (n + 1) :=
        box_mem_X_gen A (n + 1) tail c htail
      have hlt_a : ∀ t ∈ (box A (n + 1) tail c).support, ∀ x ∈ t, x < (p (Fin.last (n + 1))).1 := by
        intro t ht x hx
        have hvert := (box_support_prop A (n + 1) tail c htail t ht).2 x hx
        rcases Finset.mem_union.mp hvert with hxv | hxv
        · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
          exact lt_trans (hp.1 i.castSucc) (hp.2 i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i))
        · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
          exact hp.2 i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i)
      have hlt_b : ∀ t ∈ (box A (n + 1) tail c).support, ∀ x ∈ t, x < (p (Fin.last (n + 1))).2 := by
        intro t ht x hx
        exact lt_trans (hlt_a t ht x hx) (hp.1 (Fin.last (n + 1)))
      have hker : partialMap A n (box A (n + 1) tail c) = 0 :=
        partialMap_box_eq_zero A n tail c htail
      exact partialMap_insert_pair_eq_zero A n (box A (n + 1) tail c)
        (p (Fin.last (n + 1))).1 (p (Fin.last (n + 1))).2 hbox_mem hlt_a hlt_b hker

noncomputable def boxSpanIn (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (B : Submodule (ZMod 2) A) (n : ℕ) (V : Finset ℚ) : Submodule (ZMod 2) (Finset ℚ →₀ A) :=
  Submodule.span (ZMod 2)
    { h | ∃ p : Fin (n + 1) → ℚ × ℚ, ∃ c ∈ B, ValidBox (n + 1) p ∧ boxVerts p ⊆ V ∧
      h = box A (n + 1) p c }

lemma boxSpanIn_mono (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (B : Submodule (ZMod 2) A) (n : ℕ) {V₁ V₂ : Finset ℚ} (hV : V₁ ⊆ V₂) :
    boxSpanIn A B n V₁ ≤ boxSpanIn A B n V₂ := by
  apply Submodule.span_mono
  rintro h ⟨p, c, hc, hp, hpV, rfl⟩
  exact ⟨p, c, hc, hp, hpV.trans hV, rfl⟩

lemma lift_boxSpanIn (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (B : Submodule (ZMod 2) A) (n : ℕ) {V V' : Finset ℚ} {M m : ℚ}
    (hVM : ∀ x ∈ V, x < M) (hMm : M < m) (hMV' : M ∈ V') (hmV' : m ∈ V') (hVV' : V ⊆ V')
    {h : Finset ℚ →₀ A} (hh : h ∈ boxSpanIn A B n V) :
    Finsupp.lmapDomain A (ZMod 2) (insert M) h +
      Finsupp.lmapDomain A (ZMod 2) (insert m) h ∈ boxSpanIn A B (n + 1) V' := by
  let L : (Finset ℚ →₀ A) →ₗ[ZMod 2] (Finset ℚ →₀ A) :=
    Finsupp.lmapDomain A (ZMod 2) (insert M) + Finsupp.lmapDomain A (ZMod 2) (insert m)
  change L h ∈ boxSpanIn A B (n + 1) V'
  induction hh using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨p, c, hc, hp, hpV, rfl⟩
      let p' : Fin (n + 2) → ℚ × ℚ := Fin.snoc p (M, m)
      have hp'_valid : ValidBox (n + 2) p' := by
        constructor
        · intro i
          by_cases hi : i = Fin.last (n + 1)
          · subst hi; simp [p', hMm]
          · have hlt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
            let j : Fin (n + 1) := ⟨i.1, hlt⟩
            have hij : i = j.castSucc := Fin.ext rfl
            rw [hij]
            simpa [p'] using hp.1 j
        · intro i j hij
          by_cases hj : j = Fin.last (n + 1)
          · subst hj
            have hlt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => ne_of_lt hij (Fin.ext h'))
            let i₀ : Fin (n + 1) := ⟨i.1, hlt⟩
            have hii : i = i₀.castSucc := Fin.ext rfl
            rw [hii]
            simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
            apply hVM
            apply hpV
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
          · have hjlt : j.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h' => hj (Fin.ext h'))
            let j₀ : Fin (n + 1) := ⟨j.1, hjlt⟩
            have hilt : i.1 < n + 1 := lt_trans (Fin.lt_def.mp hij) hjlt
            let i₀ : Fin (n + 1) := ⟨i.1, hilt⟩
            have hii : i = i₀.castSucc := Fin.ext rfl
            have hjj : j = j₀.castSucc := Fin.ext rfl
            rw [hii, hjj]
            simp only [p', Fin.snoc_castSucc]
            exact hp.2 i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp (hii ▸ hjj ▸ hij))
      have hp'_verts : boxVerts p' ⊆ V' := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          by_cases hi : i = Fin.last (n + 1)
          · subst hi; simpa [p'] using hMV'
          · have hlt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
            let j : Fin (n + 1) := ⟨i.1, hlt⟩
            have hij : i = j.castSucc := Fin.ext rfl
            rw [hij]
            simp only [p', Fin.snoc_castSucc]
            exact hVV' (hpV (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
          by_cases hi : i = Fin.last (n + 1)
          · subst hi; simpa [p'] using hmV'
          · have hlt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
            let j : Fin (n + 1) := ⟨i.1, hlt⟩
            have hij : i = j.castSucc := Fin.ext rfl
            rw [hij]
            simp only [p', Fin.snoc_castSucc]
            exact hVV' (hpV (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      have heq : L (box A (n + 1) p c) = box A (n + 2) p' c := by
        have htail : (fun i : Fin (n + 1) => p' i.castSucc) = p := by
          ext i <;> simp [p']
        change Finsupp.lmapDomain A (ZMod 2) (insert M) (box A (n + 1) p c) +
            Finsupp.lmapDomain A (ZMod 2) (insert m) (box A (n + 1) p c) =
          Finsupp.lmapDomain A (ZMod 2) (insert (p' (Fin.last (n + 1))).1)
              (box A (n + 1) (fun i => p' i.castSucc) c) +
            Finsupp.lmapDomain A (ZMod 2) (insert (p' (Fin.last (n + 1))).2)
              (box A (n + 1) (fun i => p' i.castSucc) c)
        rw [htail]
        simp [p']
      rw [heq]
      exact Submodule.subset_span ⟨p', c, hc, hp'_valid, hp'_verts, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ r hx

lemma mem_boxSpanIn_of_ker_partialMap (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    (B : Submodule (ZMod 2) A) :
    ∀ (n : ℕ) (f : Finset ℚ →₀ A),
      f ∈ X_gen A (n + 1) →
      (∀ s, f s ∈ B) →
      partialMap A n f = 0 →
      f ∈ boxSpanIn A B n (f.support.biUnion id)
  | 0, f => by
      have hstrong : ∀ (N : ℕ) (f : Finset ℚ →₀ A),
          (f.support.biUnion id).card ≤ N →
          f ∈ X_gen A 1 → (∀ s, f s ∈ B) → partialMap A 0 f = 0 →
          f ∈ boxSpanIn A B 0 (f.support.biUnion id) := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ih =>
          intro f hN hfX hfB hfker
          by_cases hf0 : f = 0
          · subst hf0; exact Submodule.zero_mem _
          · let V := f.support.biUnion id
            obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hf0
            have hs₀_card : s₀.card = 1 := (mem_X_gen_iff.mp hfX) s₀ hs₀
            obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hs₀_card
            have hx₀V : x₀ ∈ V := Finset.mem_biUnion.mpr ⟨s₀, hs₀, by simp [hx₀]⟩
            have hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
            let m := V.max' hV_ne
            have hmV : m ∈ V := Finset.max'_mem V hV_ne
            have hVm_ne : (V.erase m).Nonempty := by
              by_contra hem
              rw [Finset.not_nonempty_iff_eq_empty] at hem
              have hV_sub : V ⊆ {m} := by
                intro y hy
                by_cases hym : y = m
                · simp [hym]
                · have hy_er : y ∈ V.erase m := Finset.mem_erase.mpr ⟨hym, hy⟩
                  rw [hem] at hy_er
                  exact False.elim (Finset.notMem_empty y hy_er)
              have hfsing : f = Finsupp.single {m} (f {m}) := by
                ext s
                by_cases hsm : s = {m}
                · subst hsm; simp
                · rw [Finsupp.single_apply, if_neg (Ne.symm hsm)]
                  by_contra hne
                  have hs_supp : s ∈ f.support := Finsupp.mem_support_iff.mpr hne
                  have hs_card : s.card = 1 := (mem_X_gen_iff.mp hfX) s hs_supp
                  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hs_card
                  have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨{y}, hs_supp, by simp⟩
                  have hym : y = m := Finset.mem_singleton.mp (hV_sub hyV)
                  exact hsm (by simp [hym])
              have hzero : f {m} = 0 := by
                have h0 := congrFun (congrArg DFunLike.coe hfker) ∅
                have h0' := congrFun h0 0
                rw [Finsupp.coe_zero, Pi.zero_apply, Pi.zero_apply, hfsing, partialMap_apply,
                  Finsupp.sum_single_index (by simp)] at h0'
                have hc1 : ({m} : Finset ℚ).card = 1 := Finset.card_singleton m
                have her : eraseNth 0 {m} 0 = ∅ := by simp [eraseNth, hc1]
                simpa [her] using h0'
              rw [hfsing, hzero, Finsupp.single_zero] at hf0
              exact hf0 rfl
            let M := (V.erase m).max' hVm_ne
            have hMV : M ∈ V.erase m := Finset.max'_mem (V.erase m) hVm_ne
            have hMm : M < m :=
              lt_of_le_of_ne (Finset.le_max' V M (Finset.erase_subset m V hMV)) (Finset.ne_of_mem_erase hMV)
            let p : Fin 1 → ℚ × ℚ := fun _ => (M, m)
            have hp_valid : ValidBox 1 p := ⟨fun _ => hMm, fun i j hij => False.elim (lt_irrefl _ (by fin_cases i; fin_cases j; exact hij))⟩
            have hp_verts : boxVerts p ⊆ V := by
              intro v hv
              rcases Finset.mem_union.mp hv with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                exact Finset.erase_subset m V hMV
              · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
                exact hmV
            let b := box A 1 p (f {m})
            have hb_mem : b ∈ boxSpanIn A B 0 V :=
              Submodule.subset_span ⟨p, f {m}, hfB {m}, hp_valid, hp_verts, rfl⟩
            have hb_eq : b = Finsupp.single {M} (f {m}) + Finsupp.single {m} (f {m}) := by
              simp [b, box, p, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
            let f' := f + b
            have hf'X : f' ∈ X_gen A 1 :=
              Submodule.add_mem _ hfX (box_mem_X_gen A 1 p (f {m}) hp_valid)
            have hf'B : ∀ s, f' s ∈ B := fun s =>
              Submodule.add_mem _ (hfB s) (by
                rw [hb_eq, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply]
                split_ifs <;> simp [Submodule.add_mem, hfB])
            have hf'ker : partialMap A 0 f' = 0 := by
              rw [map_add, hfker, partialMap_box_eq_zero A 0 p (f {m}) hp_valid, add_zero]
            have hV'_sub : f'.support.biUnion id ⊆ V.erase m := by
              intro y hy
              rcases Finset.mem_biUnion.mp hy with ⟨s, hs, hys⟩
              have hs_card : s.card = 1 := (mem_X_gen_iff.mp hf'X) s hs
              obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hs_card
              have hzy : y = z := Finset.mem_singleton.mp hys
              subst hzy
              have hzm : y ≠ m := by
                intro heq
                subst heq
                have hf'm : f' {m} = 0 := by
                  simp only [f', hb_eq, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
                  rw [if_neg (by intro heq; apply ne_of_lt hMm; simpa using heq)]
                  simp only [↓reduceIte, zero_add, zmod2_add_self]
                exact (Finsupp.mem_support_iff.mp hs) hf'm
              apply Finset.mem_erase.mpr ⟨hzm, _⟩
              have hsupp := Finset.mem_union.mp (Finsupp.support_add hs)
              rcases hsupp with hf_s | hb_s
              · exact Finset.mem_biUnion.mpr ⟨{y}, hf_s, by simp⟩
              · rw [hb_eq] at hb_s
                rcases Finset.mem_union.mp (Finsupp.support_add hb_s) with hM | hm_s
                · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hM)
                  have hyM : y = M := by simpa using heq
                  rw [hyM]; exact Finset.erase_subset m V hMV
                · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hm_s)
                  have hym : y = m := by simpa using heq
                  exact False.elim (hzm hym)
            have hV'_lt : (f'.support.biUnion id).card < V.card :=
              lt_of_le_of_lt (Finset.card_le_card hV'_sub) (Finset.card_erase_lt_of_mem hmV)
            have hf'_in : f' ∈ boxSpanIn A B 0 (f'.support.biUnion id) :=
              ih (f'.support.biUnion id).card (lt_of_lt_of_le hV'_lt hN) f' le_rfl hf'X hf'B hf'ker
            have hf'_inV : f' ∈ boxSpanIn A B 0 V :=
              boxSpanIn_mono A B 0 (hV'_sub.trans (Finset.erase_subset m V)) hf'_in
            have hff' : f = f' + b := by
              ext s
              simp only [f', add_assoc, zmod2_add_self, add_zero]
            have hgoal : ∀ g : Finset ℚ →₀ A, g = f' + b → g ∈ boxSpanIn A B 0 V := by
              intro g hg
              rw [hg]
              exact Submodule.add_mem _ hf'_inV hb_mem
            exact hgoal f hff'
      exact hstrong (f.support.biUnion id).card f le_rfl
  | n + 1, f => by
      have hstrong : ∀ (N : ℕ) (f : Finset ℚ →₀ A),
          (f.support.biUnion id).card ≤ N →
          f ∈ X_gen A (n + 2) → (∀ s, f s ∈ B) → partialMap A (n + 1) f = 0 →
          f ∈ boxSpanIn A B (n + 1) (f.support.biUnion id) := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ih =>
          intro f hN hfX hfB hfker
          by_cases hf0 : f = 0
          · subst hf0; exact Submodule.zero_mem _
          · let V := f.support.biUnion id
            obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hf0
            have hs₀_card : s₀.card = n + 2 := (mem_X_gen_iff.mp hfX) s₀ hs₀
            have hs₀_sub : s₀ ⊆ V := Finset.subset_biUnion_of_mem id hs₀
            have hV_ne : V.Nonempty := by
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s₀.card)
              exact ⟨x, hs₀_sub hx⟩
            let m := V.max' hV_ne
            have hmV : m ∈ V := Finset.max'_mem V hV_ne
            have hV_card : 2 ≤ V.card := by
              have h1 := Finset.card_le_card hs₀_sub
              omega
            have hVm_ne : (V.erase m).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hmV]
              omega
            let M := (V.erase m).max' hVm_ne
            have hMV : M ∈ V.erase m := Finset.max'_mem (V.erase m) hVm_ne
            have hMm : M < m :=
              lt_of_le_of_ne (Finset.le_max' V M (Finset.erase_subset m V hMV)) (Finset.ne_of_mem_erase hMV)
            let h : Finset ℚ →₀ A :=
              f.sum (fun s c => if m ∈ s then Finsupp.single (s.erase m) c else 0)
            have hh_apply : ∀ t : Finset ℚ, h t = if m ∈ t then 0 else f (insert m t) := by
              intro t
              dsimp [h]
              simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply]
              by_cases hmt : m ∈ t
              · rw [if_pos hmt]
                apply Finset.sum_eq_zero
                intro s _
                split_ifs with hms
                · rw [Finsupp.single_apply, if_neg]
                  intro heq
                  exact Finset.notMem_erase m s (heq ▸ hmt)
                · rfl
              · rw [if_neg hmt]
                by_cases hins : insert m t ∈ f.support
                · rw [Finset.sum_eq_single (insert m t)]
                  · rw [if_pos (Finset.mem_insert_self m t), Finsupp.single_apply,
                      if_pos (Finset.erase_insert hmt)]
                  · intro s _ hsne
                    split_ifs with hms
                    · rw [Finsupp.single_apply, if_neg]
                      intro heq
                      apply hsne
                      rw [← heq, Finset.insert_erase hms]
                    · rfl
                  · intro hnot; exact False.elim (hnot hins)
                · rw [Finsupp.notMem_support_iff.mp hins]
                  apply Finset.sum_eq_zero
                  intro s hs
                  split_ifs with hms
                  · rw [Finsupp.single_apply, if_neg]
                    intro heq
                    apply hins
                    rw [← heq, Finset.insert_erase hms]
                    exact hs
                  · rfl
            have hhX : h ∈ X_gen A (n + 1) := by
              rw [mem_X_gen_iff]
              intro t ht
              have hne : h t ≠ 0 := Finsupp.mem_support_iff.mp ht
              rw [hh_apply t] at hne
              by_cases hmt : m ∈ t
              · simp [hmt] at hne
              · rw [if_neg hmt] at hne
                have hins_supp : insert m t ∈ f.support := Finsupp.mem_support_iff.mpr hne
                have hins_card : (insert m t).card = n + 2 := (mem_X_gen_iff.mp hfX) _ hins_supp
                rw [Finset.card_insert_of_notMem hmt] at hins_card
                omega
            have hhB : ∀ t, h t ∈ B := fun t => by
              rw [hh_apply t]
              split_ifs <;> simp [hfB]
            have hh_lt_M : ∀ t ∈ h.support, ∀ x ∈ t, x < M := by
              intro t ht x hx
              have hne : h t ≠ 0 := Finsupp.mem_support_iff.mp ht
              rw [hh_apply t] at hne
              by_cases hmt : m ∈ t
              · simp [hmt] at hne
              · rw [if_neg hmt] at hne
                have hins_supp : insert m t ∈ f.support := Finsupp.mem_support_iff.mpr hne
                have ht_sub : t ⊆ V.erase m := by
                  intro y hy
                  apply Finset.mem_erase.mpr
                  refine ⟨fun heq => hmt (heq ▸ hy), ?_⟩
                  exact Finset.mem_biUnion.mpr ⟨insert m t, hins_supp, Finset.mem_insert_of_mem hy⟩
                have hxle : x ≤ M := Finset.le_max' (V.erase m) x (ht_sub hx)
                refine lt_of_le_of_ne hxle ?_
                intro hxeq
                subst hxeq
                have ht_card : t.card = n + 1 := (mem_X_gen_iff.mp hhX) t ht
                have hker_t : partialMap A (n + 1) f t (Fin.last (n + 1)) = 0 := by
                  rw [hfker]; simp
                rw [partialMap_apply, Finsupp.sum] at hker_t
                have hsum_single : ∑ s ∈ f.support, (if eraseNth (n + 1) s (Fin.last (n + 1)) = t then f s else 0) =
                    f (insert m t) := by
                  rw [Finset.sum_eq_single (insert m t)]
                  · have hta : ∀ y ∈ t, y < m := fun y hy =>
                      lt_of_le_of_ne (Finset.le_max' V y (Finset.erase_subset m V (ht_sub hy)))
                        (Finset.ne_of_mem_erase (ht_sub hy))
                    rw [(eraseNth_insert_gt ht_card hta).1, if_pos rfl]
                  · intro s hs hsne
                    split_ifs with her
                    · exfalso
                      have hs_card : s.card = n + 2 := (mem_X_gen_iff.mp hfX) s hs
                      let y := s.orderEmbOfFin hs_card (Fin.last (n + 1))
                      have hys : y ∈ s := Finset.orderEmbOfFin_mem s hs_card (Fin.last (n + 1))
                      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨s, hs, hys⟩
                      have her_eq : s.erase y = t := by simpa [eraseNth, hs_card] using her
                      have hx_lt_y : M < y := by
                        have hxt : M ∈ s.erase y := her_eq.symm ▸ hx
                        obtain ⟨j, hj⟩ := (mem_iff_exists_orderEmbOfFin s hs_card M).mpr (Finset.mem_of_mem_erase hxt)
                        have hjne : j ≠ Fin.last (n + 1) := by
                          intro hlast
                          rw [hlast] at hj
                          have hyM : y = M := hj
                          exact Finset.notMem_erase y s (hyM ▸ hxt)
                        have hjlt : j < Fin.last (n + 1) := lt_of_le_of_ne (Fin.le_last j) hjne
                        rw [← hj]
                        exact (s.orderEmbOfFin hs_card).strictMono hjlt
                      have hym : y = m := by
                        by_contra hyne
                        have hyVm : y ∈ V.erase m := Finset.mem_erase.mpr ⟨hyne, hyV⟩
                        have hyle : y ≤ M := Finset.le_max' (V.erase m) y hyVm
                        exact not_lt_of_ge hyle hx_lt_y
                      apply hsne
                      rw [← hym, ← her_eq, Finset.insert_erase hys]
                    · rfl
                  · intro hnot; exact False.elim (hnot hins_supp)
                rw [hsum_single] at hker_t
                exact hne hker_t
            have hh_lt_m : ∀ t ∈ h.support, ∀ x ∈ t, x < m := fun t ht x hx =>
              lt_trans (hh_lt_M t ht x hx) hMm
            have hhker : partialMap A n h = 0 := by
              ext u i
              rw [Finsupp.coe_zero, Pi.zero_apply, partialMap_apply, Finsupp.sum]
              by_cases hmu : m ∈ u
              · apply Finset.sum_eq_zero
                intro t ht
                split_ifs with heq
                · exfalso
                  have htu : m ∈ eraseNth n t i := heq.symm ▸ hmu
                  have ht_card : t.card = n + 1 := (mem_X_gen_iff.mp hhX) t ht
                  have htm : m ∈ t.erase (t.orderEmbOfFin ht_card i) := by
                    simpa [eraseNth, ht_card] using htu
                  exact lt_irrefl m (hh_lt_m t ht m (Finset.mem_of_mem_erase htm))
                · rfl
              · have hker_u : partialMap A (n + 1) f (insert m u) i.castSucc = 0 := by
                  rw [hfker]; simp
                rw [partialMap_apply, Finsupp.sum] at hker_u
                have hLHS : ∑ t ∈ h.support, (if eraseNth n t i = u then h t else 0) =
                    ∑ s ∈ f.support, (if m ∈ s ∧ eraseNth n (s.erase m) i = u then f s else 0) := by
                  have h1 : ∀ t ∈ h.support, (if eraseNth n t i = u then h t else 0) =
                      ∑ s ∈ f.support, (if m ∈ s ∧ s.erase m = t ∧ eraseNth n t i = u then f s else 0) := by
                    intro t ht
                    have hne : h t ≠ 0 := Finsupp.mem_support_iff.mp ht
                    rw [hh_apply t] at hne
                    have hmt : m ∉ t := fun hm => by simp [hm] at hne
                    rw [if_neg hmt] at hne
                    rw [hh_apply t, if_neg hmt]
                    have hins_supp : insert m t ∈ f.support := Finsupp.mem_support_iff.mpr hne
                    rw [Finset.sum_eq_single (insert m t)]
                    · simp [Finset.erase_insert hmt]
                    · intro s _ hsne
                      split_ifs with hcond
                      · exfalso
                        apply hsne
                        rw [← hcond.2.1, Finset.insert_erase hcond.1]
                      · rfl
                    · intro hnot; exact False.elim (hnot hins_supp)
                  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro s hs
                  by_cases hms : m ∈ s
                  · have hsm_supp : s.erase m ∈ h.support := by
                      rw [Finsupp.mem_support_iff, hh_apply (s.erase m),
                        if_neg (Finset.notMem_erase m s), Finset.insert_erase hms]
                      exact Finsupp.mem_support_iff.mp hs
                    rw [Finset.sum_eq_single (s.erase m)]
                    · simp [hms]
                    · intro t _ htne
                      split_ifs with hcond
                      · exact False.elim (htne hcond.2.1.symm)
                      · rfl
                    · intro hnot; exact False.elim (hnot hsm_supp)
                  · simp [hms]
                rw [hLHS]
                trans ∑ s ∈ f.support, (if eraseNth (n + 1) s i.castSucc = insert m u then f s else 0)
                · apply Finset.sum_congr rfl
                  intro s hs
                  by_cases hms : m ∈ s
                  · have hs_card : s.card = n + 2 := (mem_X_gen_iff.mp hfX) s hs
                    have hsm_card : (s.erase m).card = n + 1 := Finset.card_erase_of_mem hms |>.trans (by omega)
                    have hsm_lt : ∀ y ∈ s.erase m, y < m := fun y hy =>
                      lt_of_le_of_ne (Finset.le_max' V y (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_of_mem_erase hy⟩))
                        (Finset.ne_of_mem_erase hy)
                    have her_s : eraseNth (n + 1) s i.castSucc = insert m (eraseNth n (s.erase m) i) := by
                      conv_lhs => rw [← Finset.insert_erase hms]
                      exact (eraseNth_insert_gt hsm_card hsm_lt).2 i
                    rw [her_s]
                    have hnot_er : m ∉ eraseNth n (s.erase m) i := by
                      intro hm
                      have hm' : m ∈ (s.erase m).erase ((s.erase m).orderEmbOfFin hsm_card i) := by
                        simp [eraseNth, hsm_card] at hm
                      exact Finset.notMem_erase m s (Finset.mem_of_mem_erase hm')
                    have heq : insert m (eraseNth n (s.erase m) i) = insert m u ↔
                        eraseNth n (s.erase m) i = u := by
                      constructor
                      · intro h1
                        rw [← Finset.erase_insert hnot_er, h1, Finset.erase_insert hmu]
                      · intro h1; rw [h1]
                    simp [hms, heq]
                  · have hnot_er : m ∉ eraseNth (n + 1) s i.castSucc := by
                      intro hm
                      have hs_card : s.card = n + 2 := (mem_X_gen_iff.mp hfX) s hs
                      have hm' : m ∈ s.erase (s.orderEmbOfFin hs_card i.castSucc) := by
                        simpa [eraseNth, hs_card] using hm
                      exact hms (Finset.mem_of_mem_erase hm')
                    have hne : eraseNth (n + 1) s i.castSucc ≠ insert m u := fun h1 =>
                      hnot_er (h1 ▸ Finset.mem_insert_self m u)
                    simp [hms, hne]
                · exact hker_u
            have hh_in : h ∈ boxSpanIn A B n (h.support.biUnion id) :=
              mem_boxSpanIn_of_ker_partialMap A B n h hhX hhB hhker
            have hVh_lt : ∀ x ∈ h.support.biUnion id, x < M := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
              exact hh_lt_M t ht x hxt
            have hVh_sub : h.support.biUnion id ⊆ V := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
              have hne : h t ≠ 0 := Finsupp.mem_support_iff.mp ht
              rw [hh_apply t] at hne
              by_cases hmt : m ∈ t
              · simp [hmt] at hne
              · rw [if_neg hmt] at hne
                exact Finset.mem_biUnion.mpr ⟨insert m t, Finsupp.mem_support_iff.mpr hne,
                  Finset.mem_insert_of_mem hxt⟩
            let Lh := Finsupp.lmapDomain A (ZMod 2) (insert M) h +
              Finsupp.lmapDomain A (ZMod 2) (insert m) h
            have hLh_mem : Lh ∈ boxSpanIn A B (n + 1) V :=
              lift_boxSpanIn A B n hVh_lt hMm (Finset.erase_subset m V hMV) hmV hVh_sub hh_in
            have hLh_X : Lh ∈ X_gen A (n + 2) := by
              rw [mem_X_gen_iff]
              intro s hs
              rcases Finset.mem_union.mp (Finsupp.support_add hs) with h1 | h2
              · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
                have ht_card : t.card = n + 1 := (mem_X_gen_iff.mp hhX) t ht
                have hnot : M ∉ t := fun hm => lt_irrefl M (hh_lt_M t ht M hm)
                simp [Finset.card_insert_of_notMem hnot, ht_card]
              · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h2)
                have ht_card : t.card = n + 1 := (mem_X_gen_iff.mp hhX) t ht
                have hnot : m ∉ t := fun hm => lt_irrefl m (hh_lt_m t ht m hm)
                simp [Finset.card_insert_of_notMem hnot, ht_card]
            have hLh_B : ∀ s, Lh s ∈ B := by
              have hlmap_B : ∀ (a : ℚ) (s : Finset ℚ),
                  Finsupp.lmapDomain A (ZMod 2) (insert a) h s ∈ B := by
                intro a s
                simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum,
                  Finsupp.coe_finsetSum, Finset.sum_apply]
                apply Submodule.sum_mem
                intro t _
                rw [Finsupp.single_apply]
                split_ifs
                · exact hhB t
                · exact Submodule.zero_mem B
              intro s
              change Finsupp.lmapDomain A (ZMod 2) (insert M) h s +
                Finsupp.lmapDomain A (ZMod 2) (insert m) h s ∈ B
              exact Submodule.add_mem _ (hlmap_B M s) (hlmap_B m s)
            have hLh_ker : partialMap A (n + 1) Lh = 0 :=
              partialMap_insert_pair_eq_zero A n h M m hhX hh_lt_M hh_lt_m hhker
            let f' := f + Lh
            have hf'X : f' ∈ X_gen A (n + 2) := Submodule.add_mem _ hfX hLh_X
            have hf'B : ∀ s, f' s ∈ B := fun s => Submodule.add_mem _ (hfB s) (hLh_B s)
            have hf'ker : partialMap A (n + 1) f' = 0 := by
              rw [map_add, hfker, hLh_ker, add_zero]
            have hm_not_f' : ∀ s ∈ f'.support, m ∉ s := by
              intro s hs hms
              have hne : f' s ≠ 0 := Finsupp.mem_support_iff.mp hs
              have hLh_s : Lh s = f s := by
                have hm_not_sm : m ∉ s.erase m := Finset.notMem_erase m s
                have hM_not : ∀ t ∈ h.support, M ∉ t :=
                  fun t ht hm => lt_irrefl M (hh_lt_M t ht M hm)
                have hm_not : ∀ t ∈ h.support, m ∉ t :=
                  fun t ht hm => lt_irrefl m (hh_lt_m t ht m hm)
                have hM_term : Finsupp.lmapDomain A (ZMod 2) (insert M) h s = 0 := by
                  rw [lmapDomain_insert_apply_of_notMem A M h hM_not s]
                  split_ifs with hMs
                  · rw [hh_apply, if_pos (Finset.mem_erase.mpr ⟨(ne_of_lt hMm).symm, hms⟩)]
                  · rfl
                have hm_term : Finsupp.lmapDomain A (ZMod 2) (insert m) h s = h (s.erase m) := by
                  rw [lmapDomain_insert_apply_of_notMem A m h hm_not s, if_pos hms]
                change Finsupp.lmapDomain A (ZMod 2) (insert M) h s +
                  Finsupp.lmapDomain A (ZMod 2) (insert m) h s = f s
                rw [hM_term, zero_add, hm_term,
                  hh_apply (s.erase m), if_neg hm_not_sm, Finset.insert_erase hms]
              apply hne
              change f s + Lh s = 0
              rw [hLh_s, zmod2_add_self]
            have hV'_sub : f'.support.biUnion id ⊆ V.erase m := by
              intro y hy
              rcases Finset.mem_biUnion.mp hy with ⟨s, hs, hys⟩
              have hym : y ≠ m := fun heq => hm_not_f' s hs (heq ▸ hys)
              apply Finset.mem_erase.mpr ⟨hym, _⟩
              rcases Finset.mem_union.mp (Finsupp.support_add hs) with hfs | hLs
              · exact Finset.mem_biUnion.mpr ⟨s, hfs, hys⟩
              · rcases Finset.mem_union.mp (Finsupp.support_add hLs) with hMs | hms'
                · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hMs)
                  rcases Finset.mem_insert.mp hys with rfl | hyt
                  · exact Finset.erase_subset m V hMV
                  · exact hVh_sub (Finset.mem_biUnion.mpr ⟨t, ht, hyt⟩)
                · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hms')
                  rcases Finset.mem_insert.mp hys with rfl | hyt
                  · exact False.elim (hym rfl)
                  · exact hVh_sub (Finset.mem_biUnion.mpr ⟨t, ht, hyt⟩)
            have hV'_lt : (f'.support.biUnion id).card < V.card :=
              lt_of_le_of_lt (Finset.card_le_card hV'_sub) (Finset.card_erase_lt_of_mem hmV)
            have hf'_in : f' ∈ boxSpanIn A B (n + 1) (f'.support.biUnion id) :=
              ih (f'.support.biUnion id).card (lt_of_lt_of_le hV'_lt hN) f' le_rfl hf'X hf'B hf'ker
            have hf'_inV : f' ∈ boxSpanIn A B (n + 1) V :=
              boxSpanIn_mono A B (n + 1) (hV'_sub.trans (Finset.erase_subset m V)) hf'_in
            have hff' : f = f' + Lh := by
              ext s
              simp only [f', add_assoc, zmod2_add_self, add_zero]
            have hgoal : ∀ g : Finset ℚ →₀ A, g = f' + Lh → g ∈ boxSpanIn A B (n + 1) V := by
              intro g hg
              rw [hg]
              exact Submodule.add_mem _ hf'_inV hLh_mem
            exact hgoal f hff'
      exact hstrong (f.support.biUnion id).card f le_rfl

end Boxes

section Isolation

noncomputable def boxLM (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    ∀ (k : ℕ), (Fin k → ℚ × ℚ) → A →ₗ[ZMod 2] (Finset ℚ →₀ A)
  | 0, _ => Finsupp.lsingle ∅
  | k + 1, p =>
      let tail : Fin k → ℚ × ℚ := fun i => p i.castSucc
      let ab := p (Fin.last k)
      (Finsupp.lmapDomain A (ZMod 2) (insert ab.1)).comp (boxLM A k tail) +
      (Finsupp.lmapDomain A (ZMod 2) (insert ab.2)).comp (boxLM A k tail)

lemma boxLM_apply (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    ∀ (k : ℕ) (p : Fin k → ℚ × ℚ) (c : A), boxLM A k p c = box A k p c
  | 0, _, _ => rfl
  | k + 1, p, c => by
      dsimp [boxLM, box]
      rw [boxLM_apply A k]

noncomputable def coeffSub (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (W : Submodule (ZMod 2) (Finset ℚ →₀ A)) : Submodule (ZMod 2) A :=
  ⨅ p : { p : Fin (n + 1) → ℚ × ℚ // ValidBox (n + 1) p }, W.comap (boxLM A (n + 1) p.1)

lemma mem_coeffSub_iff (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (W : Submodule (ZMod 2) (Finset ℚ →₀ A)) (c : A) :
    c ∈ coeffSub A n W ↔
      ∀ p : Fin (n + 1) → ℚ × ℚ, ValidBox (n + 1) p → box A (n + 1) p c ∈ W := by
  simp only [coeffSub, Submodule.mem_iInf, Submodule.mem_comap, boxLM_apply, Subtype.forall]

def pairSeq (n : ℕ) (p : Fin (n + 1) → ℚ × ℚ) (idx : Fin (2 * (n + 1))) : ℚ :=
  if idx.1 % 2 = 0 then (p ⟨idx.1 / 2, by omega⟩).1 else (p ⟨idx.1 / 2, by omega⟩).2

lemma strictMono_pairSeq (n : ℕ) (p : Fin (n + 1) → ℚ × ℚ) (hp : ValidBox (n + 1) p) :
    StrictMono (pairSeq n p) := by
  intro i j hij
  dsimp [pairSeq]
  have hij_val : i.1 < j.1 := hij
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · have hi_even : i.1 % 2 = 0 := by omega
    have hj_odd : j.1 % 2 ≠ 0 := by omega
    rw [if_pos hi_even, if_neg hj_odd]
    have hidx : (⟨i.1 / 2, by omega⟩ : Fin (n + 1)) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
    rw [hidx]
    exact hp.1 _
  · have hdiv_lt : (⟨i.1 / 2, by omega⟩ : Fin (n + 1)) < ⟨j.1 / 2, by omega⟩ := by
      change i.1 / 2 < j.1 / 2
      omega
    have h1 : (if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1 else (p ⟨i.1 / 2, by omega⟩).2) ≤
        (p ⟨i.1 / 2, by omega⟩).2 := by
      split_ifs
      · exact le_of_lt (hp.1 _)
      · exact le_rfl
    have h2 : (p ⟨j.1 / 2, by omega⟩).1 ≤
        (if j.1 % 2 = 0 then (p ⟨j.1 / 2, by omega⟩).1 else (p ⟨j.1 / 2, by omega⟩).2) := by
      split_ifs
      · exact le_rfl
      · exact le_of_lt (hp.1 _)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hp.2 _ _ hdiv_lt) h2)

lemma box_orbit (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (p₀ p : Fin (n + 1) → ℚ × ℚ) (hp₀ : ValidBox (n + 1) p₀) (hp : ValidBox (n + 1) p)
    (c : A) :
    ∃ g : ℚ ≃o ℚ, act_gen A g (box A (n + 1) p₀ c) = box A (n + 1) p c := by
  obtain ⟨g, hg⟩ := exists_orderIso_map_fin (2 * (n + 1)) (pairSeq n p₀) (pairSeq n p)
    (strictMono_pairSeq n p₀ hp₀) (strictMono_pairSeq n p hp)
  refine ⟨g, ?_⟩
  rw [act_gen_box]
  congr 1
  ext i
  · have h1 := hg ⟨2 * i.1, by omega⟩
    have hdiv : (⟨(2 * i.1) / 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
    dsimp [pairSeq] at h1
    rw [hdiv] at h1
    split_ifs at h1
    · exact h1
    · omega
  · have h2 := hg ⟨2 * i.1 + 1, by omega⟩
    have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
    dsimp [pairSeq] at h2
    rw [hdiv] at h2
    split_ifs at h2
    · omega
    · exact h2

lemma box_pigeon_pairs (k : ℕ) (p : Fin k → ℚ × ℚ) (hp : ValidBox k p)
    (t : Finset ℚ) (ht : t.card = k)
    (hhit : ∀ i : Fin k, (p i).1 ∈ t ∨ (p i).2 ∈ t) :
    (∀ i : Fin k, ((p i).1 ∈ t ∧ (p i).2 ∉ t) ∨ ((p i).1 ∉ t ∧ (p i).2 ∈ t)) ∧
    (∀ v ∈ t, ∃ i : Fin k, v = (p i).1 ∨ v = (p i).2) := by
  let pairs : Fin k → Finset ℚ := fun i => t ∩ {(p i).1, (p i).2}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) pairs := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hv1 := (Finset.mem_inter.mp hvi).2
    have hv2 := (Finset.mem_inter.mp hvj).2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : v ≤ (p i).2 := by
        rcases Finset.mem_insert.mp hv1 with rfl | hv1'
        · exact le_of_lt (hp.1 i)
        · rw [Finset.mem_singleton.mp hv1']
      have h2 : (p j).1 ≤ v := by
        rcases Finset.mem_insert.mp hv2 with rfl | hv2'
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hv2']; exact le_of_lt (hp.1 j)
      exact not_lt_of_ge (le_trans h2 h1) (hp.2 i j hlt)
    · have h1 : v ≤ (p j).2 := by
        rcases Finset.mem_insert.mp hv2 with rfl | hv2'
        · exact le_of_lt (hp.1 j)
        · rw [Finset.mem_singleton.mp hv2']
      have h2 : (p i).1 ≤ v := by
        rcases Finset.mem_insert.mp hv1 with rfl | hv1'
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hv1']; exact le_of_lt (hp.1 i)
      exact not_lt_of_ge (le_trans h2 h1) (hp.2 j i hlt)
  have hcard_ge : ∀ i : Fin k, 1 ≤ (pairs i).card := by
    intro i
    rcases hhit i with h1 | h2
    · exact Finset.card_pos.mpr ⟨(p i).1, Finset.mem_inter.mpr ⟨h1, Finset.mem_insert_self _ _⟩⟩
    · exact Finset.card_pos.mpr ⟨(p i).2, Finset.mem_inter.mpr ⟨h2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
  have hsub : Finset.univ.biUnion pairs ⊆ t :=
    Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left)
  have hsum_le : ∑ i : Fin k, (pairs i).card ≤ t.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcard_one : ∀ i : Fin k, (pairs i).card = 1 := by
    intro i
    have hsum_ge : ∑ _j : Fin k, 1 ≤ ∑ j : Fin k, (pairs j).card :=
      Finset.sum_le_sum (fun j _ => hcard_ge j)
    have h1 : ∑ _j : Fin k, 1 = k := by simp
    by_contra hne
    have hgt : 2 ≤ (pairs i).card := by have := hcard_ge i; omega
    have hsum_gt : ∑ _j : Fin k, 1 < ∑ j : Fin k, (pairs j).card := by
      apply Finset.sum_lt_sum (fun j _ => hcard_ge j)
      exact ⟨i, Finset.mem_univ i, by omega⟩
    omega
  have hbiUnion_eq : Finset.univ.biUnion pairs = t := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_biUnion hdisj]
    have h1 : ∑ i : Fin k, (pairs i).card = k := by simp [hcard_one]
    omega
  constructor
  · intro i
    rcases hhit i with h1 | h2
    · refine Or.inl ⟨h1, fun h2 => ?_⟩
      have hsub_p : {(p i).1, (p i).2} ⊆ pairs i := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_inter.mpr ⟨h1, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_inter.mpr ⟨h2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have h2le : 2 ≤ (pairs i).card := by
        rw [← Finset.card_pair (ne_of_lt (hp.1 i))]
        exact Finset.card_le_card hsub_p
      have := hcard_one i
      omega
    · refine Or.inr ⟨fun h1 => ?_, h2⟩
      have hsub_p : {(p i).1, (p i).2} ⊆ pairs i := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_inter.mpr ⟨h1, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_inter.mpr ⟨h2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have h2le : 2 ≤ (pairs i).card := by
        rw [← Finset.card_pair (ne_of_lt (hp.1 i))]
        exact Finset.card_le_card hsub_p
      have := hcard_one i
      omega
  · intro v hvt
    rw [← hbiUnion_eq] at hvt
    rcases Finset.mem_biUnion.mp hvt with ⟨i, _, hvi⟩
    have hvi' := (Finset.mem_inter.mp hvi).2
    rcases Finset.mem_insert.mp hvi' with rfl | hvi''
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr (Finset.mem_singleton.mp hvi'')⟩

lemma box_apply (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    ∀ (k : ℕ) (p : Fin k → ℚ × ℚ) (c : A), ValidBox k p →
      ∀ t : Finset ℚ, box A k p c t =
        if t.card = k ∧ ∀ i : Fin k, (p i).1 ∈ t ∨ (p i).2 ∈ t then c else 0
  | 0, p, c, _, t => by
      simp only [box, Finsupp.single_apply, Finset.card_eq_zero]
      have htriv : (∀ i : Fin 0, (p i).1 ∈ t ∨ (p i).2 ∈ t) ↔ True :=
        ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
      simp only [htriv, and_true]
      by_cases ht : t = ∅
      · simp [ht]
      · rw [if_neg (Ne.symm ht), if_neg ht]
  | k + 1, p, c, hp, t => by
      have htail := validBox_castSucc hp
      let tail : Fin k → ℚ × ℚ := fun i => p i.castSucc
      let a := (p (Fin.last k)).1
      let b := (p (Fin.last k)).2
      have hlt_a : ∀ u ∈ (box A k tail c).support, ∀ x ∈ u, x < a := by
        intro u hu x hx
        have hvert := (box_support_prop A k tail c htail u hu).2 x hx
        rcases Finset.mem_union.mp hvert with hxv | hxv
        · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
          exact lt_trans (hp.1 i.castSucc) (hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i))
        · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
          exact hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)
      have hlt_b : ∀ u ∈ (box A k tail c).support, ∀ x ∈ u, x < b :=
        fun u hu x hx => lt_trans (hlt_a u hu x hx) (hp.1 (Fin.last k))
      have ha_not : ∀ u ∈ (box A k tail c).support, a ∉ u :=
        fun u hu hm => lt_irrefl a (hlt_a u hu a hm)
      have hb_not : ∀ u ∈ (box A k tail c).support, b ∉ u :=
        fun u hu hm => lt_irrefl b (hlt_b u hu b hm)
      change Finsupp.lmapDomain A (ZMod 2) (insert a) (box A k tail c) t +
          Finsupp.lmapDomain A (ZMod 2) (insert b) (box A k tail c) t = _
      rw [lmapDomain_insert_apply_of_notMem A a _ ha_not t,
        lmapDomain_insert_apply_of_notMem A b _ hb_not t,
        box_apply A k tail c htail (t.erase a),
        box_apply A k tail c htail (t.erase b)]
      have hnot_in_tail : ∀ i : Fin k, (tail i).1 < a ∧ (tail i).2 < a := fun i =>
        ⟨lt_trans (hp.1 i.castSucc) (hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)),
         hp.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)⟩
      have ha_ne_tail : ∀ i : Fin k, a ≠ (tail i).1 ∧ a ≠ (tail i).2 := fun i =>
        ⟨ne_of_gt (hnot_in_tail i).1, ne_of_gt (hnot_in_tail i).2⟩
      have hb_ne_tail : ∀ i : Fin k, b ≠ (tail i).1 ∧ b ≠ (tail i).2 := fun i =>
        ⟨ne_of_gt (lt_trans (hnot_in_tail i).1 (hp.1 (Fin.last k))),
         ne_of_gt (lt_trans (hnot_in_tail i).2 (hp.1 (Fin.last k)))⟩
      have hpigeon : ¬ (a ∈ t ∧ b ∈ t ∧ t.card = k + 1 ∧ ∀ i : Fin k, (tail i).1 ∈ t ∨ (tail i).2 ∈ t) := by
        rintro ⟨hat, hbt, hcard, hhit⟩
        have hhit' : ∀ i : Fin (k + 1), (p i).1 ∈ t ∨ (p i).2 ∈ t := by
          intro i
          by_cases hi : i = Fin.last k
          · subst hi; exact Or.inl hat
          · have hlt : i.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
            exact hhit ⟨i.1, hlt⟩
        have huniq := (box_pigeon_pairs (k + 1) p hp t hcard hhit').1 (Fin.last k)
        rcases huniq with ⟨_, hn⟩ | ⟨hn, _⟩
        · exact hn hbt
        · exact hn hat
      by_cases hat : a ∈ t
      · by_cases hbt : b ∈ t
        · rw [if_pos hat, if_pos hbt]
          have hc1 : ¬ ((t.erase a).card = k ∧ ∀ i : Fin k, (tail i).1 ∈ t.erase a ∨ (tail i).2 ∈ t.erase a) := by
            rintro ⟨h1, h2⟩
            have hcardt : t.card = k + 1 := by
              have := Finset.card_erase_add_one hat
              omega
            have h2' : ∀ i : Fin k, (tail i).1 ∈ t ∨ (tail i).2 ∈ t := fun i =>
              (h2 i).elim (fun hx => Or.inl (Finset.mem_of_mem_erase hx))
                (fun hx => Or.inr (Finset.mem_of_mem_erase hx))
            exact hpigeon ⟨hat, hbt, hcardt, h2'⟩
          have hc2 : ¬ ((t.erase b).card = k ∧ ∀ i : Fin k, (tail i).1 ∈ t.erase b ∨ (tail i).2 ∈ t.erase b) := by
            rintro ⟨h1, h2⟩
            have hcardt : t.card = k + 1 := by
              have := Finset.card_erase_add_one hbt
              omega
            have h2' : ∀ i : Fin k, (tail i).1 ∈ t ∨ (tail i).2 ∈ t := fun i =>
              (h2 i).elim (fun hx => Or.inl (Finset.mem_of_mem_erase hx))
                (fun hx => Or.inr (Finset.mem_of_mem_erase hx))
            exact hpigeon ⟨hat, hbt, hcardt, h2'⟩
          have hRHS : ¬ (t.card = k + 1 ∧ ∀ i : Fin (k + 1), (p i).1 ∈ t ∨ (p i).2 ∈ t) := by
            rintro ⟨h1, h2⟩
            exact hpigeon ⟨hat, hbt, h1, fun i => h2 i.castSucc⟩
          rw [if_neg hc1, if_neg hc2, if_neg hRHS, add_zero]
        · rw [if_pos hat, if_neg hbt, add_zero]
          have hiff : ((t.erase a).card = k ∧ ∀ i : Fin k, (tail i).1 ∈ t.erase a ∨ (tail i).2 ∈ t.erase a) ↔
              (t.card = k + 1 ∧ ∀ i : Fin (k + 1), (p i).1 ∈ t ∨ (p i).2 ∈ t) := by
            constructor
            · rintro ⟨h1, h2⟩
              have hcardt : t.card = k + 1 := by
                have := Finset.card_erase_add_one hat
                omega
              refine ⟨hcardt, fun i => ?_⟩
              by_cases hi : i = Fin.last k
              · subst hi; exact Or.inl hat
              · have hlt : i.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
                let j : Fin k := ⟨i.1, hlt⟩
                have hij : i = j.castSucc := Fin.ext rfl
                rw [hij]
                exact (h2 j).elim (fun hx => Or.inl (Finset.mem_of_mem_erase hx))
                  (fun hx => Or.inr (Finset.mem_of_mem_erase hx))
            · rintro ⟨h1, h2⟩
              refine ⟨by rw [Finset.card_erase_of_mem hat, h1]; omega, fun i => ?_⟩
              rcases h2 i.castSucc with hx | hx
              · exact Or.inl (Finset.mem_erase.mpr ⟨(ha_ne_tail i).1.symm, hx⟩)
              · exact Or.inr (Finset.mem_erase.mpr ⟨(ha_ne_tail i).2.symm, hx⟩)
          exact if_congr hiff rfl rfl
      · by_cases hbt : b ∈ t
        · rw [if_neg hat, if_pos hbt, zero_add]
          have hiff : ((t.erase b).card = k ∧ ∀ i : Fin k, (tail i).1 ∈ t.erase b ∨ (tail i).2 ∈ t.erase b) ↔
              (t.card = k + 1 ∧ ∀ i : Fin (k + 1), (p i).1 ∈ t ∨ (p i).2 ∈ t) := by
            constructor
            · rintro ⟨h1, h2⟩
              have hcardt : t.card = k + 1 := by
                have := Finset.card_erase_add_one hbt
                omega
              refine ⟨hcardt, fun i => ?_⟩
              by_cases hi : i = Fin.last k
              · subst hi; exact Or.inr hbt
              · have hlt : i.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' => hi (Fin.ext h'))
                let j : Fin k := ⟨i.1, hlt⟩
                have hij : i = j.castSucc := Fin.ext rfl
                rw [hij]
                exact (h2 j).elim (fun hx => Or.inl (Finset.mem_of_mem_erase hx))
                  (fun hx => Or.inr (Finset.mem_of_mem_erase hx))
            · rintro ⟨h1, h2⟩
              refine ⟨by rw [Finset.card_erase_of_mem hbt, h1]; omega, fun i => ?_⟩
              rcases h2 i.castSucc with hx | hx
              · exact Or.inl (Finset.mem_erase.mpr ⟨(hb_ne_tail i).1.symm, hx⟩)
              · exact Or.inr (Finset.mem_erase.mpr ⟨(hb_ne_tail i).2.symm, hx⟩)
          exact if_congr hiff rfl rfl
        · rw [if_neg hat, if_neg hbt, add_zero]
          have hRHS : ¬ (t.card = k + 1 ∧ ∀ i : Fin (k + 1), (p i).1 ∈ t ∨ (p i).2 ∈ t) := by
            rintro ⟨_, h2⟩
            rcases h2 (Fin.last k) with h | h
            · exact hat h
            · exact hbt h
          rw [if_neg hRHS]

lemma isolate_box (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (W : Submodule (ZMod 2) (Finset ℚ →₀ A))
    (hW : W ≤ X_gen A (n + 1))
    (hinv : ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, act_gen A g f ∈ W)
    {f : Finset ℚ →₀ A} (hfW : f ∈ W) {s : Finset ℚ} (hs_supp : s ∈ f.support) :
    ∃ p₀ : Fin (n + 1) → ℚ × ℚ, ValidBox (n + 1) p₀ ∧ box A (n + 1) p₀ (f s) ∈ W := by
  have hs_card : s.card = n + 1 := (mem_X_gen_iff.mp (hW hfW)) s hs_supp
  let S : Finset ℚ := f.support.biUnion id
  let x : Fin (n + 1) → ℚ := fun i => s.orderEmbOfFin hs_card i
  let x' : Fin (n + 1) → ℚ := fun i =>
    let abv := S.filter (fun v => x i < v)
    if hne : abv.Nonempty then (x i + abv.min' hne) / 2 else x i + 1
  have hx_lt : ∀ i, x i < x' i := by
    intro i
    dsimp [x']
    split_ifs with hne
    · have hlt : x i < (S.filter (fun v => x i < v)).min' hne :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      linarith
    · linarith
  have hgap : ∀ i, ∀ v ∈ S, x i < v → x' i < v := by
    intro i v hvS hxv
    dsimp [x']
    have hv_mem : v ∈ S.filter (fun w => x i < w) := Finset.mem_filter.mpr ⟨hvS, hxv⟩
    have hne : (S.filter (fun w => x i < w)).Nonempty := ⟨v, hv_mem⟩
    rw [dif_pos hne]
    have hmin_le : (S.filter (fun w => x i < w)).min' hne ≤ v := Finset.min'_le _ v hv_mem
    have hx_lt_min : x i < (S.filter (fun w => x i < w)).min' hne :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    linarith
  have hx_mem_S : ∀ i, x i ∈ S := fun i =>
    Finset.mem_biUnion.mpr ⟨s, hs_supp, Finset.orderEmbOfFin_mem s hs_card i⟩
  have hx'_not_S : ∀ i, x' i ∉ S := fun i hmem =>
    lt_irrefl (x' i) (hgap i (x' i) hmem (hx_lt i))
  have hx_strict : StrictMono x := (s.orderEmbOfFin hs_card).strictMono
  have hp₀_valid : ValidBox (n + 1) (fun i => (x i, x' i)) := by
    refine ⟨hx_lt, fun i j hij => ?_⟩
    exact hgap i (x j) (hx_mem_S j) (hx_strict hij)
  have hx'_strict : StrictMono x' := fun i j hij =>
    lt_trans (hp₀_valid.2 i j hij) (hx_lt j)
  let S_upTo : ℕ → Finset ℚ := fun j =>
    S ∪ (Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j)).image x'
  let hasAllBelow : ℕ → Finset ℚ → Prop := fun j t =>
    ∀ i : Fin (n + 1), i.1 < j → (x i ∈ t ∧ x' i ∉ t) ∨ (x i ∉ t ∧ x' i ∈ t)
  let proj : ℕ → ℚ → ℚ := fun j =>
    Nat.rec id (fun k acc v =>
      if hk : k < n + 1 then (if v = x' ⟨k, hk⟩ then x ⟨k, hk⟩ else acc v) else acc v) j
  have hproj_x : ∀ (j : ℕ) (i : Fin (n + 1)), proj j (x i) = x i := by
    intro j i
    induction j with
    | zero => rfl
    | succ k ihk =>
        change (if hk : k < n + 1 then (if x i = x' ⟨k, hk⟩ then x ⟨k, hk⟩ else proj k (x i)) else proj k (x i)) = x i
        split_ifs with hk heq
        · exact False.elim (hx'_not_S ⟨k, hk⟩ (heq ▸ hx_mem_S i))
        · exact ihk
        · exact ihk
  have hproj_x' : ∀ (j : ℕ) (i : Fin (n + 1)), i.1 < j → proj j (x' i) = x i := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ k ihk =>
        intro i hi
        change (if hk : k < n + 1 then (if x' i = x' ⟨k, hk⟩ then x ⟨k, hk⟩ else proj k (x' i)) else proj k (x' i)) = x i
        by_cases hk : k < n + 1
        · rw [dif_pos hk]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hne : x' i ≠ x' ⟨k, hk⟩ := ne_of_lt (hx'_strict (show i < ⟨k, hk⟩ from hlt))
            rw [if_neg hne]
            exact ihk i hlt
          · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
            subst hieq
            simp
        · rw [dif_neg hk]
          have hlt : i.1 < k := by omega
          exact ihk i hlt
  have hproj_S : ∀ (j : ℕ) (v : ℚ), v ∉ S_upTo j → proj j v = v := by
    intro j
    induction j with
    | zero => intro v _; rfl
    | succ k ihk =>
        intro v hv
        have hS_mono : S_upTo k ⊆ S_upTo (k + 1) := by
          intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact Finset.mem_union_left _ h1
          · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        change (if hk : k < n + 1 then (if v = x' ⟨k, hk⟩ then x ⟨k, hk⟩ else proj k v) else proj k v) = v
        by_cases hk : k < n + 1
        · rw [dif_pos hk]
          have hne : v ≠ x' ⟨k, hk⟩ := by
            intro heq
            apply hv
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k⟩, heq.symm⟩)
          rw [if_neg hne]
          exact ihk v (fun hmem => hv (hS_mono hmem))
        · rw [dif_neg hk]
          exact ihk v (fun hmem => hv (hS_mono hmem))
  have hstep : ∀ (j : ℕ), j ≤ n + 1 → ∃ fj ∈ W,
      (∀ t ∈ fj.support, t ⊆ S_upTo j) ∧
      (∀ t : Finset ℚ, fj t = if hasAllBelow j t then f (t.image (proj j)) else 0) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨f, hfW, fun t ht => (Finset.subset_biUnion_of_mem id ht).trans Finset.subset_union_left, fun t => ?_⟩
        have htriv : hasAllBelow 0 t ↔ True := ⟨fun _ => trivial, fun _ i hi => by omega⟩
        simp [htriv, proj]
    | succ j ihj =>
        intro hj_le
        have hj : j < n + 1 := Nat.lt_of_succ_le hj_le
        obtain ⟨fj, hfjW, hfj_supp, hfj_val⟩ := ihj (Nat.le_of_lt hj)
        let xj := x ⟨j, hj⟩
        let x'j := x' ⟨j, hj⟩
        have hxj_mem : xj ∈ S_upTo j := Finset.mem_union_left _ (hx_mem_S ⟨j, hj⟩)
        have hx'j_not : x'j ∉ S_upTo j := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hx'_not_S ⟨j, hj⟩ h1
          · rcases Finset.mem_image.mp h2 with ⟨i, hi, heq⟩
            have hilt : i < ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
            exact ne_of_lt (hx'_strict hilt) heq
        have hgap_j : ∀ v ∈ S_upTo j, xj < v → x'j < v := by
          intro v hv hlt
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact hgap ⟨j, hj⟩ v h1 hlt
          · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
            have hilt : i < ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
            have hlt2 : x' i < xj := hp₀_valid.2 i ⟨j, hj⟩ hilt
            exact False.elim (lt_irrefl _ (lt_trans hlt hlt2))
        have hg_ex : ∃ g : ℚ ≃o ℚ, g xj = x'j ∧ ∀ v ∈ S_upTo j, v ≠ xj → g v = v := by
          let m := (S_upTo j).card
          let a : Fin m → ℚ := (S_upTo j).orderEmbOfFin rfl
          obtain ⟨idx, hidx⟩ := (mem_iff_exists_orderEmbOfFin (S_upTo j) rfl xj).mpr hxj_mem
          let b : Fin m → ℚ := fun k => if k = idx then x'j else a k
          have ha_strict : StrictMono a := ((S_upTo j).orderEmbOfFin rfl).strictMono
          have hb_strict : StrictMono b := by
            intro k₁ k₂ hk
            dsimp [b]
            by_cases h1 : k₁ = idx <;> by_cases h2 : k₂ = idx
            · subst h1 h2; exact False.elim (lt_irrefl _ hk)
            · subst h1
              rw [if_pos rfl, if_neg h2]
              have hlt_a : xj < a k₂ := by rw [← hidx]; exact ha_strict hk
              exact hgap_j (a k₂) (Finset.orderEmbOfFin_mem (S_upTo j) rfl k₂) hlt_a
            · subst h2
              rw [if_neg h1, if_pos rfl]
              have hlt_a : a k₁ < xj := by rw [← hidx]; exact ha_strict hk
              exact lt_trans hlt_a (hx_lt ⟨j, hj⟩)
            · rw [if_neg h1, if_neg h2]
              exact ha_strict hk
          obtain ⟨g, hg⟩ := exists_orderIso_map_fin m a b ha_strict hb_strict
          refine ⟨g, ?_, ?_⟩
          · rw [← hidx, hg idx]
            simp [b]
          · intro v hv hne
            obtain ⟨k, hk⟩ := (mem_iff_exists_orderEmbOfFin (S_upTo j) rfl v).mpr hv
            have hkne : k ≠ idx := fun heq => hne (hk ▸ hidx ▸ congrArg a heq)
            rw [← hk]
            change g (a k) = a k
            rw [hg k]
            simp [b, hkne]
        obtain ⟨g, hgx, hg_fix⟩ := hg_ex
        let fj' := act_gen A g fj + fj
        refine ⟨fj', Submodule.add_mem _ (hinv g fj hfjW) hfjW, ?_, ?_⟩
        · intro t ht
          rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
            intro v hv
            rcases Finset.mem_map.mp hv with ⟨w, hwu, rfl⟩
            have hwS : w ∈ S_upTo j := hfj_supp u hu hwu
            by_cases hwx : w = xj
            · subst hwx
              change g xj ∈ S_upTo (j + 1)
              rw [hgx]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self j⟩, rfl⟩)
            · change g w ∈ S_upTo (j + 1)
              rw [hg_fix w hwS hwx]
              rcases Finset.mem_union.mp hwS with hs1 | hs2
              · exact Finset.mem_union_left _ hs1
              · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩, rfl⟩)
          · intro v hv
            have hvS : v ∈ S_upTo j := hfj_supp t h2 hv
            rcases Finset.mem_union.mp hvS with hs1 | hs2
            · exact Finset.mem_union_left _ hs1
            · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        · intro t
          have hfj_zero_of_not : ∀ u : Finset ℚ, ¬ u ⊆ S_upTo j → fj u = 0 := fun u hu =>
            Finsupp.notMem_support_iff.mp (fun hsupp => hu (hfj_supp u hsupp))
          have hf_zero_of_not : ∀ u : Finset ℚ, ¬ u ⊆ S_upTo (j + 1) → f (u.image (proj (j + 1))) = 0 := by
            intro u hu
            rw [Finset.not_subset] at hu
            obtain ⟨v, hvu, hvnot⟩ := hu
            apply Finsupp.notMem_support_iff.mp
            intro hsupp
            have hvS : v ∈ S := Finset.mem_biUnion.mpr
              ⟨u.image (proj (j + 1)), hsupp, by rw [← hproj_S (j + 1) v hvnot]; exact Finset.mem_image_of_mem _ hvu⟩
            exact hvnot (Finset.mem_union_left _ hvS)
          have hxj_not_g : g.symm xj ∉ S_upTo j := by
            intro hmem
            by_cases heq : g.symm xj = xj
            · have h1 : xj = g xj := by
                have h2 := congrArg g heq
                simpa using h2
              rw [hgx] at h1
              exact ne_of_lt (hx_lt ⟨j, hj⟩) h1
            · have h1 : xj = g (g.symm xj) := (g.apply_symm_apply xj).symm
              rw [hg_fix _ hmem heq] at h1
              exact heq h1.symm
          dsimp [fj']
          rw [act_gen_apply_eq]
          by_cases ht_sub : t ⊆ S_upTo (j + 1)
          · have hgsymm_x'j : g.symm x'j = xj := g.symm_apply_eq.mpr hgx.symm
            have hgsymm_fix : ∀ v ∈ S_upTo j, v ≠ xj → g.symm v = v := by
              intro v hv hne
              exact g.symm_apply_eq.mpr (hg_fix v hv hne).symm
            have hnot_below : ∀ i : Fin (n + 1), i.1 < j → x i ≠ xj ∧ x i ≠ x'j ∧ x' i ≠ xj ∧ x' i ≠ x'j := by
              intro i hi
              have hilt : i < ⟨j, hj⟩ := hi
              refine ⟨ne_of_lt (hx_strict hilt), ne_of_lt (lt_trans (hx_strict hilt) (hx_lt ⟨j, hj⟩)),
                ne_of_lt (hp₀_valid.2 i ⟨j, hj⟩ hilt), ne_of_lt (hx'_strict hilt)⟩
            have hhas_iff : ∀ u : Finset ℚ,
                hasAllBelow (j + 1) u ↔
                  hasAllBelow j u ∧ ((xj ∈ u ∧ x'j ∉ u) ∨ (xj ∉ u ∧ x'j ∈ u)) := by
              intro u
              constructor
              · intro h
                refine ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨j, hj⟩ (Nat.lt_succ_self j)⟩
              · rintro ⟨h1, h2⟩ i hi
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · exact h1 i hlt
                · have hieq : i = ⟨j, hj⟩ := Fin.ext heq
                  simpa [hieq] using h2
            have hproj_step : ∀ v : ℚ, proj (j + 1) v = if v = x'j then xj else proj j v := by
              intro v
              change (if hk : j < n + 1 then (if v = x' ⟨j, hk⟩ then x ⟨j, hk⟩ else proj j v) else proj j v) = _
              rw [dif_pos hj]
            by_cases hxjt : xj ∈ t
            · by_cases hx'jt : x'j ∈ t
              · have h1 : fj (t.map g.symm.toEmbedding) = 0 := by
                  apply hfj_zero_of_not
                  intro hsub
                  exact hxj_not_g (hsub (Finset.mem_map.mpr ⟨xj, hxjt, rfl⟩))
                have h2 : fj t = 0 := hfj_zero_of_not t (fun hsub => hx'j_not (hsub hx'jt))
                have hnot_all : ¬ hasAllBelow (j + 1) t := by
                  intro h
                  rcases (hhas_iff t).mp h |>.2 with ⟨_, hn⟩ | ⟨hn, _⟩
                  · exact hn hx'jt
                  · exact hn hxjt
                rw [h1, h2, zero_add, if_neg hnot_all]
              · have h1 : fj (t.map g.symm.toEmbedding) = 0 := by
                  apply hfj_zero_of_not
                  intro hsub
                  exact hxj_not_g (hsub (Finset.mem_map.mpr ⟨xj, hxjt, rfl⟩))
                rw [h1, zero_add, hfj_val t]
                have hhas : hasAllBelow (j + 1) t ↔ hasAllBelow j t := by
                  rw [hhas_iff]
                  simp [hxjt, hx'jt]
                have himg : t.image (proj (j + 1)) = t.image (proj j) := by
                  apply Finset.image_congr
                  intro v hvt
                  rw [hproj_step]
                  have hne : v ≠ x'j := fun heq => hx'jt (heq ▸ hvt)
                  rw [if_neg hne]
                rw [himg, if_congr hhas.symm rfl rfl]
            · by_cases hx'jt : x'j ∈ t
              · have h2 : fj t = 0 := hfj_zero_of_not t (fun hsub => hx'j_not (hsub hx'jt))
                rw [h2, add_zero]
                let t' := insert xj (t.erase x'j)
                have hmap_eq : t.map g.symm.toEmbedding = t' := by
                  ext v
                  simp only [t', Finset.mem_insert, Finset.mem_erase, Finset.mem_map]
                  constructor
                  · rintro ⟨w, hwt, rfl⟩
                    by_cases hwx' : w = x'j
                    · subst hwx'; exact Or.inl hgsymm_x'j
                    · have hwS : w ∈ S_upTo j := by
                        rcases Finset.mem_union.mp (ht_sub hwt) with hs1 | hs2
                        · exact Finset.mem_union_left _ hs1
                        · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
                          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_filter.mp hi).2 with hlt | heq
                          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
                          · have hieq : i = ⟨j, hj⟩ := Fin.ext heq
                            exact False.elim (hwx' (congrArg x' hieq))
                      have hwx : w ≠ xj := fun heq => hxjt (heq ▸ hwt)
                      change g.symm w = xj ∨ g.symm w ≠ x'j ∧ g.symm w ∈ t
                      rw [hgsymm_fix w hwS hwx]
                      exact Or.inr ⟨hwx', hwt⟩
                  · rintro (rfl | ⟨hwx', hwt⟩)
                    · exact ⟨x'j, hx'jt, hgsymm_x'j⟩
                    · have hvS : v ∈ S_upTo j := by
                        rcases Finset.mem_union.mp (ht_sub hwt) with hs1 | hs2
                        · exact Finset.mem_union_left _ hs1
                        · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
                          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_filter.mp hi).2 with hlt | heq
                          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
                          · have hieq : i = ⟨j, hj⟩ := Fin.ext heq
                            exact False.elim (hwx' (congrArg x' hieq))
                      have hvx : v ≠ xj := fun heq => hxjt (heq ▸ hwt)
                      exact ⟨v, hwt, hgsymm_fix v hvS hvx⟩
                rw [hmap_eq, hfj_val t']
                have hhas : hasAllBelow (j + 1) t ↔ hasAllBelow j t' := by
                  rw [hhas_iff]
                  simp only [hxjt, hx'jt, not_false_eq_true, not_true_eq_false, and_false,
                    and_true, false_or]
                  constructor
                  · intro h i hi
                    have hnb := hnot_below i hi
                    rcases h i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnb.2.1, h1⟩),
                        fun hm => h2 (by rcases Finset.mem_insert.mp hm with heq | hm'; exact False.elim (hnb.2.2.1 heq); exact Finset.mem_of_mem_erase hm')⟩
                    · exact Or.inr ⟨fun hm => h1 (by rcases Finset.mem_insert.mp hm with heq | hm'; exact False.elim (hnb.1 heq); exact Finset.mem_of_mem_erase hm'),
                        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnb.2.2.2, h2⟩)⟩
                  · intro h i hi
                    have hnb := hnot_below i hi
                    rcases h i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · refine Or.inl ⟨?_, fun hm => h2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnb.2.2.2, hm⟩))⟩
                      rcases Finset.mem_insert.mp h1 with heq | hm'
                      · exact False.elim (hnb.1 heq)
                      · exact Finset.mem_of_mem_erase hm'
                    · refine Or.inr ⟨fun hm => h1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnb.2.1, hm⟩)), ?_⟩
                      rcases Finset.mem_insert.mp h2 with heq | hm'
                      · exact False.elim (hnb.2.2.1 heq)
                      · exact Finset.mem_of_mem_erase hm'
                have himg : t.image (proj (j + 1)) = t'.image (proj j) := by
                  ext w
                  simp only [Finset.mem_image, t', Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨v, hvt, rfl⟩
                    by_cases hvx' : v = x'j
                    · subst hvx'
                      refine ⟨xj, Or.inl rfl, ?_⟩
                      rw [hproj_step, if_pos rfl, hproj_x]
                    · refine ⟨v, Or.inr ⟨hvx', hvt⟩, ?_⟩
                      rw [hproj_step, if_neg hvx']
                  · rintro ⟨v, (rfl | ⟨hvx', hvt⟩), rfl⟩
                    · refine ⟨x'j, hx'jt, ?_⟩
                      rw [hproj_step, if_pos rfl, hproj_x]
                    · refine ⟨v, hvt, ?_⟩
                      rw [hproj_step, if_neg hvx']
                rw [himg, if_congr hhas.symm rfl rfl]
              · have hmap_eq : t.map g.symm.toEmbedding = t := by
                  ext v
                  simp only [Finset.mem_map]
                  constructor
                  · rintro ⟨w, hwt, rfl⟩
                    have hwS : w ∈ S_upTo j := by
                      rcases Finset.mem_union.mp (ht_sub hwt) with hs1 | hs2
                      · exact Finset.mem_union_left _ hs1
                      · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
                        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_filter.mp hi).2 with hlt | heq
                        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
                        · have hieq : i = ⟨j, hj⟩ := Fin.ext heq
                          have hmem : x' ⟨j, hj⟩ ∈ t := congrArg x' hieq ▸ hwt
                          exact False.elim (hx'jt hmem)
                    have hne : w ≠ xj := fun heq => hxjt (heq ▸ hwt)
                    change g.symm w ∈ t
                    rwa [hgsymm_fix w hwS hne]
                  · intro hvt
                    have hvS : v ∈ S_upTo j := by
                      rcases Finset.mem_union.mp (ht_sub hvt) with hs1 | hs2
                      · exact Finset.mem_union_left _ hs1
                      · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
                        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_filter.mp hi).2 with hlt | heq
                        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
                        · have hieq : i = ⟨j, hj⟩ := Fin.ext heq
                          have hmem : x' ⟨j, hj⟩ ∈ t := congrArg x' hieq ▸ hvt
                          exact False.elim (hx'jt hmem)
                    have hne : v ≠ xj := fun heq => hxjt (heq ▸ hvt)
                    exact ⟨v, hvt, hgsymm_fix v hvS hne⟩
                have hnot_all : ¬ hasAllBelow (j + 1) t := by
                  intro h
                  rcases (hhas_iff t).mp h |>.2 with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hxjt h1
                  · exact hx'jt h2
                rw [hmap_eq, zmod2_add_self, if_neg hnot_all]
          · have hS_mono : S_upTo j ⊆ S_upTo (j + 1) := by
              intro w hw
              rcases Finset.mem_union.mp hw with hs1 | hs2
              · exact Finset.mem_union_left _ hs1
              · rcases Finset.mem_image.mp hs2 with ⟨i, hi, rfl⟩
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩, rfl⟩)
            have h1 : fj (t.map g.symm.toEmbedding) = 0 := by
              apply hfj_zero_of_not
              intro hsub
              rw [Finset.not_subset] at ht_sub
              obtain ⟨v, hvt, hvnot⟩ := ht_sub
              have hgs_mem : g.symm v ∈ S_upTo j := hsub (Finset.mem_map.mpr ⟨v, hvt, rfl⟩)
              by_cases hgs_x : g.symm v = xj
              · have hv_eq : v = x'j := by
                  have := congrArg g hgs_x
                  simpa [hgx] using this
                apply hvnot
                rw [hv_eq]
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self j⟩, rfl⟩)
              · have hv_eq : v = g.symm v := by
                  have := hg_fix (g.symm v) hgs_mem hgs_x
                  simpa using this
                apply hvnot
                rw [hv_eq]
                exact hS_mono hgs_mem
            have h2 : fj t = 0 := by
              apply hfj_zero_of_not
              intro hsub
              exact ht_sub (hsub.trans hS_mono)
            rw [h1, h2, zero_add, hf_zero_of_not t ht_sub]
            split_ifs <;> rfl
  obtain ⟨fn, hfnW, _, hfn_val⟩ := hstep (n + 1) le_rfl
  let p₀ : Fin (n + 1) → ℚ × ℚ := fun i => (x i, x' i)
  refine ⟨p₀, hp₀_valid, ?_⟩
  have heq : fn = box A (n + 1) p₀ (f s) := by
    have hpigeon_eq : ∀ t : Finset ℚ, t.card = n + 1 →
        (∀ i : Fin (n + 1), x i ∈ t ∨ x' i ∈ t) →
        hasAllBelow (n + 1) t ∧ t.image (proj (n + 1)) = s := by
      intro t ht_card hhit
      obtain ⟨huniq, hcov⟩ := box_pigeon_pairs (n + 1) p₀ hp₀_valid t ht_card hhit
      constructor
      · intro i _; exact huniq i
      · ext w
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨v, hvt, rfl⟩
          obtain ⟨i, hi | hi⟩ := hcov v hvt
          · rw [hi]; dsimp only [p₀]; rw [hproj_x (n + 1) i]; exact Finset.orderEmbOfFin_mem s hs_card i
          · rw [hi]; dsimp only [p₀]; rw [hproj_x' (n + 1) i i.2]; exact Finset.orderEmbOfFin_mem s hs_card i
        · intro hws
          obtain ⟨i, hi⟩ := (mem_iff_exists_orderEmbOfFin s hs_card w).mpr hws
          subst hi
          rcases hhit i with h1 | h2
          · exact ⟨x i, h1, hproj_x (n + 1) i⟩
          · exact ⟨x' i, h2, hproj_x' (n + 1) i i.2⟩
    ext t
    rw [box_apply A (n + 1) p₀ (f s) hp₀_valid t, hfn_val t]
    by_cases hcond : t.card = n + 1 ∧ ∀ i : Fin (n + 1), (p₀ i).1 ∈ t ∨ (p₀ i).2 ∈ t
    · rw [if_pos hcond]
      obtain ⟨hhas, himg⟩ := hpigeon_eq t hcond.1 hcond.2
      rw [if_pos hhas, himg]
    · rw [if_neg hcond]
      split_ifs with hhas
      · by_contra hne
        have ht_supp : t ∈ fn.support := by
          rw [Finsupp.mem_support_iff, hfn_val t, if_pos hhas]
          intro hzero
          apply hne
          exact hzero
        have ht_card : t.card = n + 1 := (mem_X_gen_iff.mp (hW hfnW)) t ht_supp
        have hhit : ∀ i : Fin (n + 1), (p₀ i).1 ∈ t ∨ (p₀ i).2 ∈ t := fun i =>
          (hhas i i.2).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
        exact hcond ⟨ht_card, hhit⟩
      · rfl
  rwa [← heq]

lemma mem_coeffSub_of_mem (A : Type) [AddCommGroup A] [Module (ZMod 2) A] (n : ℕ)
    (W : Submodule (ZMod 2) (Finset ℚ →₀ A))
    (hW : W ≤ X_gen A (n + 1))
    (hinv : ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, act_gen A g f ∈ W)
    {f : Finset ℚ →₀ A} (hfW : f ∈ W) (s : Finset ℚ) :
    f s ∈ coeffSub A n W := by
  by_cases hfs : f s = 0
  · rw [hfs]; exact Submodule.zero_mem _
  · have hs_supp : s ∈ f.support := Finsupp.mem_support_iff.mpr hfs
    obtain ⟨p₀, hp₀, hbox_mem⟩ := isolate_box A n W hW hinv hfW hs_supp
    rw [mem_coeffSub_iff]
    intro p hp
    obtain ⟨g, hg⟩ := box_orbit A n p₀ p hp₀ hp (f s)
    rw [← hg]
    exact hinv g _ hbox_mem

end Isolation

section Finiteness

lemma main_gen : ∀ (k : ℕ) (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Finite A],
    {W : Submodule (ZMod 2) (Finset ℚ →₀ A) |
      W ≤ X_gen A k ∧ ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, act_gen A g f ∈ W}.Finite
  | 0, A, _, _, _ => by
      have hfin_X : Finite (X_gen A 0) := by
        apply Finite.of_injective (fun f : X_gen A 0 => f.1 ∅)
        intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
        apply Subtype.ext
        ext s
        by_cases hs : s = ∅
        · subst hs; exact heq
        · have h1 : f₁ s = 0 := by
            by_contra hne
            have hc := (mem_X_gen_iff.mp hf₁) s (Finsupp.mem_support_iff.mpr hne)
            exact hs (Finset.card_eq_zero.mp hc)
          have h2 : f₂ s = 0 := by
            by_contra hne
            have hc := (mem_X_gen_iff.mp hf₂) s (Finsupp.mem_support_iff.mpr hne)
            exact hs (Finset.card_eq_zero.mp hc)
          exact h1.trans h2.symm
      let T : Set (Submodule (ZMod 2) (Finset ℚ →₀ A)) :=
        {W | W ≤ X_gen A 0 ∧ ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, act_gen A g f ∈ W}
      let Φ : Submodule (ZMod 2) (Finset ℚ →₀ A) → Set (X_gen A 0) :=
        fun W => { x | x.1 ∈ W }
      have hInj : Set.InjOn Φ T := by
        intro W₁ hW₁ W₂ hW₂ heq
        ext f
        constructor
        · intro hf
          have hmem : (⟨f, hW₁.1 hf⟩ : X_gen A 0) ∈ Φ W₁ := hf
          rw [heq] at hmem
          exact hmem
        · intro hf
          have hmem : (⟨f, hW₂.1 hf⟩ : X_gen A 0) ∈ Φ W₂ := hf
          rw [← heq] at hmem
          exact hmem
      exact Set.Finite.of_finite_image (Set.toFinite (Φ '' T)) hInj
  | n + 1, A, _, _, _ => by
      let T : Set (Submodule (ZMod 2) (Finset ℚ →₀ A)) :=
        {W | W ≤ X_gen A (n + 1) ∧ ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, act_gen A g f ∈ W}
      let T₁ : Set (Submodule (ZMod 2) (Finset ℚ →₀ (Fin (n + 1) → A))) :=
        {V | V ≤ X_gen (Fin (n + 1) → A) n ∧ ∀ g : ℚ ≃o ℚ, ∀ f ∈ V, act_gen (Fin (n + 1) → A) g f ∈ V}
      have hT₁ : T₁.Finite := main_gen n (Fin (n + 1) → A)
      have hfin_sub : Finite (Submodule (ZMod 2) A) :=
        Finite.of_injective (fun B : Submodule (ZMod 2) A => (B : Set A)) SetLike.coe_injective
      let T₂ : Set (Submodule (ZMod 2) A) := Set.univ
      have hT₂ : T₂.Finite := Set.toFinite T₂
      have hprod : (T₁ ×ˢ T₂).Finite := hT₁.prod hT₂
      let Φ : Submodule (ZMod 2) (Finset ℚ →₀ A) →
          Submodule (ZMod 2) (Finset ℚ →₀ (Fin (n + 1) → A)) × Submodule (ZMod 2) A :=
        fun W => (W.map (partialMap A n), coeffSub A n W)
      have himg_sub : Φ '' T ⊆ T₁ ×ˢ T₂ := by
        rintro _ ⟨W, hW, rfl⟩
        refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
        · rintro _ ⟨f, hfW, rfl⟩
          exact partialMap_mem_X_gen A n (hW.1 hfW)
        · rintro g _ ⟨f, hfW, rfl⟩
          rw [← partialMap_act_gen]
          exact ⟨act_gen A g f, hW.2 g f hfW, rfl⟩
      have hInj : Set.InjOn Φ T := by
        intro W₁ hW₁ W₂ hW₂ heq
        have hmap : W₁.map (partialMap A n) = W₂.map (partialMap A n) := congrArg Prod.fst heq
        have hcoeff : coeffSub A n W₁ = coeffSub A n W₂ := congrArg Prod.snd heq
        have hsub : ∀ U₁ U₂ : Submodule (ZMod 2) (Finset ℚ →₀ A),
            U₁ ≤ X_gen A (n + 1) → (∀ g : ℚ ≃o ℚ, ∀ f ∈ U₁, act_gen A g f ∈ U₁) →
            U₂ ≤ X_gen A (n + 1) → (∀ g : ℚ ≃o ℚ, ∀ f ∈ U₂, act_gen A g f ∈ U₂) →
            U₁.map (partialMap A n) = U₂.map (partialMap A n) →
            coeffSub A n U₁ = coeffSub A n U₂ →
            U₁ ≤ U₂ := by
          intro U₁ U₂ hU₁ hinv₁ hU₂ hinv₂ hm hc f hf₁
          have hf_map : partialMap A n f ∈ U₂.map (partialMap A n) := by
            rw [← hm]
            exact ⟨f, hf₁, rfl⟩
          rcases hf_map with ⟨f', hf'₂, hf'_eq⟩
          let h := f + f'
          have hhX : h ∈ X_gen A (n + 1) := Submodule.add_mem _ (hU₁ hf₁) (hU₂ hf'₂)
          have hhB : ∀ s, h s ∈ coeffSub A n U₂ := fun s => by
            dsimp [h]
            apply Submodule.add_mem
            · rw [← hc]
              exact mem_coeffSub_of_mem A n U₁ hU₁ hinv₁ hf₁ s
            · exact mem_coeffSub_of_mem A n U₂ hU₂ hinv₂ hf'₂ s
          have hhker : partialMap A n h = 0 := by
            dsimp [h]
            rw [map_add, hf'_eq, zmod2_add_self]
          have hh_span : h ∈ boxSpanIn A (coeffSub A n U₂) n (h.support.biUnion id) :=
            mem_boxSpanIn_of_ker_partialMap A (coeffSub A n U₂) n h hhX hhB hhker
          have hspan_le : boxSpanIn A (coeffSub A n U₂) n (h.support.biUnion id) ≤ U₂ := by
            apply Submodule.span_le.mpr
            rintro _ ⟨p, c, hc_mem, hp, _, rfl⟩
            exact (mem_coeffSub_iff A n U₂ c).mp hc_mem p hp
          have hhU₂ : h ∈ U₂ := hspan_le hh_span
          have hff' : f = h + f' := by
            ext s
            simp only [h, add_assoc, zmod2_add_self, add_zero]
          rw [hff']
          exact Submodule.add_mem _ hhU₂ hf'₂
        exact le_antisymm
          (hsub W₁ W₂ hW₁.1 hW₁.2 hW₂.1 hW₂.2 hmap hcoeff)
          (hsub W₂ W₁ hW₂.1 hW₂.2 hW₁.1 hW₁.2 hmap.symm hcoeff.symm)
      exact Set.Finite.of_finite_image (hprod.subset himg_sub) hInj

end Finiteness

theorem OMA.solution : type_of% @OMA.S_mo_428659.main := by
  exact fun k => main_gen k (ZMod 2)
