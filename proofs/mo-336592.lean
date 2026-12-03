import OMAStatements.S_mo_336592
import Mathlib.GroupTheory.Nilpotent

-- Problem: Maximal factorization of finite simple groups and no extra intermediate
-- Upstream: formal-conjectures statements/mo-336592.lean:0 (declaration OMA.S_mo_336592.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target cleanly and completely.

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B hA hB hAB hmid
  have hne : A ≠ B := by
    intro h
    subst h
    apply hA.1
    ext g
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    exact A.mul_mem ha hb
  have hAnB_lt_A : A ⊓ B < A := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have hle : A ≤ B := inf_eq_left.mp h
    exact hB.1 (hA.2 B (lt_of_le_of_ne hle hne))
  have hAnB_lt_B : A ⊓ B < B := by
    refine lt_of_le_of_ne inf_le_right ?_
    intro h
    have hle : B ≤ A := inf_eq_right.mp h
    exact hA.1 (hB.2 A (lt_of_le_of_ne hle hne.symm))
  have hA_ne_bot : A ≠ ⊥ := by
    intro h
    apply hB.1
    ext g
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    rw [h, Subgroup.mem_bot] at ha
    simpa [ha] using hb
  have hB_ne_bot : B ≠ ⊥ := by
    intro h
    apply hA.1
    ext g
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    rw [h, Subgroup.mem_bot] at hb
    simpa [hb] using ha
  have hnormA : Subgroup.normalizer (A : Set G) = A := by
    rcases eq_or_lt_of_le (Subgroup.le_normalizer (H := A)) with h | h
    · exact h.symm
    · have htop : Subgroup.normalizer (A : Set G) = ⊤ := hA.2 _ h
      have hN : A.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases hN.eq_bot_or_eq_top with rfl | rfl
      · exact absurd rfl hA_ne_bot
      · exact absurd rfl hA.1
  have hnormB : Subgroup.normalizer (B : Set G) = B := by
    rcases eq_or_lt_of_le (Subgroup.le_normalizer (H := B)) with h | h
    · exact h.symm
    · have htop : Subgroup.normalizer (B : Set G) = ⊤ := hB.2 _ h
      have hN : B.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases hN.eq_bot_or_eq_top with rfl | rfl
      · exact absurd rfl hB_ne_bot
      · exact absurd rfl hB.1
  have hnot_conj : ∀ g : G, A.map (MulAut.conj g).toMonoidHom ≠ B := by
    intro g hconj
    obtain ⟨a, ha, b, hb, hab⟩ := hAB g⁻¹
    have hg : g = b⁻¹ * a⁻¹ := by
      calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
        _ = (a * b)⁻¹ := by rw [hab]
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    have hle : A ≤ B := by
      intro x hx
      have hmem : a * x * a⁻¹ ∈ A := A.mul_mem (A.mul_mem ha hx) (A.inv_mem ha)
      have hmap : (MulAut.conj g) (a * x * a⁻¹) ∈ B := by
        rw [← hconj]
        exact ⟨a * x * a⁻¹, hmem, rfl⟩
      have hval : (MulAut.conj g) (a * x * a⁻¹) = b⁻¹ * x * b := by
        simp only [MulAut.conj_apply, hg]
        group
      rw [hval] at hmap
      have hx' : b * (b⁻¹ * x * b) * b⁻¹ ∈ B := B.mul_mem (B.mul_mem hb hmap) (B.inv_mem hb)
      simpa [mul_assoc] using hx'
    exact hB.1 (hA.2 B (lt_of_le_of_ne hle hne))
  have hnot_conj' : ∀ g : G, B.map (MulAut.conj g).toMonoidHom ≠ A := by
    intro g hconj
    apply hnot_conj g⁻¹
    rw [← hconj, Subgroup.map_map]
    have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
      ext x
      simp [MulAut.conj_apply, mul_assoc]
    rw [hid, Subgroup.map_id]
  have hconj_bounds : ∀ (g : G) (K : Subgroup G),
      g ∈ Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) → A ⊓ B < K → K < ⊤ →
      A ⊓ B < K.map (MulAut.conj g).toMonoidHom ∧ K.map (MulAut.conj g).toMonoidHom < ⊤ := by
    intro g K hg hlt1 hlt2
    have hfix : (A ⊓ B).map (MulAut.conj g).toMonoidHom = A ⊓ B := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Subgroup.mem_normalizer_iff.mp hg y).mp hy
      · intro hx
        refine ⟨g⁻¹ * x * g, (Subgroup.mem_normalizer_iff''.mp hg x).mp hx, ?_⟩
        group
    constructor
    · refine lt_of_le_of_ne ?_ ?_
      · rw [← hfix]
        exact Subgroup.map_mono hlt1.le
      · intro heq
        apply hlt1.ne
        refine le_antisymm hlt1.le ?_
        intro k hk
        have hkm : (MulAut.conj g) k ∈ A ⊓ B := by
          rw [heq]
          exact ⟨k, hk, rfl⟩
        exact (Subgroup.mem_normalizer_iff.mp hg k).mpr hkm
    · refine lt_of_le_of_ne le_top ?_
      intro heq
      apply hlt2.ne
      ext x
      simp only [Subgroup.mem_top, iff_true]
      have hx : (MulAut.conj g) x ∈ K.map (MulAut.conj g).toMonoidHom := by
        rw [heq]
        trivial
      rcases hx with ⟨y, hy, hyx⟩
      have : y = x := (MulAut.conj g).injective hyx
      rwa [← this]
  have hnorm : Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) = A ⊓ B := by
    refine le_antisymm ?_ Subgroup.le_normalizer
    intro g hg
    have hA' := hconj_bounds g A hg hAnB_lt_A (lt_top_iff_ne_top.mpr hA.1)
    have hAmap : A.map (MulAut.conj g).toMonoidHom = A :=
      (hmid _ hA'.1 hA'.2).resolve_right (hnot_conj g)
    have hgA : g ∈ A := by
      rw [← hnormA, Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [← hAmap]
        exact ⟨x, hx, rfl⟩
      · intro hx
        rw [← hAmap] at hx
        rcases hx with ⟨y, hy, hyx⟩
        have : y = x := (MulAut.conj g).injective hyx
        rwa [← this]
    have hB' := hconj_bounds g B hg hAnB_lt_B (lt_top_iff_ne_top.mpr hB.1)
    have hBmap : B.map (MulAut.conj g).toMonoidHom = B :=
      (hmid _ hB'.1 hB'.2).resolve_left (hnot_conj' g)
    have hgB : g ∈ B := by
      rw [← hnormB, Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [← hBmap]
        exact ⟨x, hx, rfl⟩
      · intro hx
        rw [← hBmap] at hx
        rcases hx with ⟨y, hy, hyx⟩
        have : y = x := (MulAut.conj g).injective hyx
        rwa [← this]
    exact ⟨hgA, hgB⟩
  refine ⟨hnorm, ?_⟩
  intro p hp hpg
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hle⟩ := hpg.exists_le_sylow
  refine ⟨P, le_antisymm ?_ hle⟩
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
  have hnc : NormalizerCondition (P : Subgroup G) := Group.normalizerCondition_of_isNilpotent
  have hKnorm :
      Subgroup.normalizer (((A ⊓ B).subgroupOf (P : Subgroup G) : Subgroup (P : Subgroup G)) : Set (P : Subgroup G)) =
        (A ⊓ B).subgroupOf (P : Subgroup G) := by
    refine le_antisymm ?_ Subgroup.le_normalizer
    intro x hx
    have hxG : (x : G) ∈ Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro n
      constructor
      · intro hn
        have hnP : n ∈ (P : Subgroup G) := hle hn
        exact (Subgroup.mem_normalizer_iff.mp hx ⟨n, hnP⟩).mp hn
      · intro hn
        have hnP : (x : G) * n * (x : G)⁻¹ ∈ (P : Subgroup G) := hle hn
        have hnP' : n ∈ (P : Subgroup G) := by
          have hmem := (P : Subgroup G).mul_mem
            ((P : Subgroup G).mul_mem ((P : Subgroup G).inv_mem x.2) hnP) x.2
          simpa [mul_assoc] using hmem
        exact (Subgroup.mem_normalizer_iff.mp hx ⟨n, hnP'⟩).mpr hn
    rw [hnorm] at hxG
    exact hxG
  have htop : (A ⊓ B).subgroupOf (P : Subgroup G) = ⊤ :=
    (normalizerCondition_iff_only_full_group_self_normalizing.mp hnc) _ hKnorm
  exact Subgroup.subgroupOf_eq_top.mp htop
