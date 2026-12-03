import OMAStatements.S_mo_474055
import Mathlib.Topology.Maps.Proper.Basic

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR, _, f, hf, horder⟩
    let D : Set X := {x | R x x}
    have hD : IsClosed D :=
      hR.preimage (continuous_id.prodMk continuous_id)
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    letI : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
    have hcontinuous : Continuous f := continuous_coinduced_rng
    let G : Set (D × D) := {xy | f xy.1 ≤ f xy.2}
    have hG : IsClosed G := by
      convert hR.preimage
        (continuous_subtype_val.prodMap continuous_subtype_val :
          Continuous (Prod.map (Subtype.val : D → X) (Subtype.val : D → X))) using 1
      ext ⟨x, y⟩
      exact (horder x y).symm
    let E : Set (D × D) := {xy | f xy.1 = f xy.2}
    have hE : IsClosed E := by
      convert hG.inter (hG.preimage continuous_swap) using 1
      ext ⟨x, y⟩
      change (f x = f y) ↔ (f x ≤ f y ∧ f y ≤ f x)
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    have hclosed : IsClosedMap f := by
      intro S hS
      have hsaturation : f ⁻¹' (f '' S) = Prod.fst '' (E ∩ Prod.snd ⁻¹' S) := by
        ext x
        constructor
        · rintro ⟨a, ha, hax⟩
          exact ⟨(x, a), ⟨hax.symm, ha⟩, rfl⟩
        · rintro ⟨⟨z, a⟩, ⟨hza, ha⟩, rfl⟩
          exact ⟨a, ha, hza.symm⟩
      have hc : IsClosed (f ⁻¹' (f '' S)) := by
        rw [hsaturation]
        exact ((hE.inter (hS.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
      exact ⟨hc.isOpen_compl⟩
    have hproper : IsProperMap f := by
      refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
        ⟨hcontinuous, hclosed, ?_⟩
      intro p
      obtain ⟨a, rfl⟩ := hf p
      exact (hE.preimage (continuous_id.prodMk continuous_const :
        Continuous (fun x : D => (x, a)))).isCompact
    have hP : IsClosed {uv : P × P | uv.1 ≤ uv.2} := by
      convert (hproper.prodMap hproper).isClosedMap G hG using 1
      ext ⟨p, q⟩
      constructor
      · intro hpq
        obtain ⟨x, rfl⟩ := hf p
        obtain ⟨y, rfl⟩ := hf q
        exact ⟨(x, y), hpq, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, he⟩
        rw [← he]
        exact hxy
    have hT2 : T2Space P := by
      apply t2_iff_isClosed_diagonal.mpr
      convert hP.inter (hP.preimage continuous_swap) using 1
      ext ⟨p, q⟩
      change (p = q) ↔ (p ≤ q ∧ q ≤ p)
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    exact ⟨D, inferInstance, hD, hT2, hP, f, hcontinuous, hf⟩
  · rintro ⟨D, t, hD, _, horder, f, hf, hsurj⟩
    letI : TopologicalSpace P := t
    let R (x y : X) : Prop :=
      ∃ (hx : x ∈ D) (hy : y ∈ D), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    refine ⟨R, ?_, ?_, ?_⟩
    · let G : Set (D × D) := {xy | f xy.1 ≤ f xy.2}
      have hG : IsClosed G := horder.preimage (hf.prodMap hf)
      let v : D → X := Subtype.val
      have hv : IsClosedEmbedding v := hD.isClosedEmbedding_subtypeVal
      convert (hv.prodMap hv).isClosedMap G hG using 1
      ext xy
      constructor
      · rintro ⟨hx, hy, hxy⟩
        exact ⟨(⟨xy.1, hx⟩, ⟨xy.2, hy⟩), hxy, Prod.eta xy⟩
      · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, rfl⟩
        exact ⟨hx, hy, hxy⟩
    · intro x y z hxy hyz
      obtain ⟨hx, _, hxy⟩ := hxy
      obtain ⟨_, hz, hyz⟩ := hyz
      exact ⟨hx, hz, le_trans hxy hyz⟩
    · let toD (x : {x : X // R x x}) : D :=
        ⟨x.val, by obtain ⟨hx, _, _⟩ := x.property; exact hx⟩
      refine ⟨f ∘ toD, ?_, ?_⟩
      · intro p
        obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj p
        exact ⟨⟨x, hx, hx, le_rfl⟩, rfl⟩
      · intro x y
        constructor
        · rintro ⟨_, _, hxy⟩
          exact hxy
        · intro hxy
          exact ⟨(toD x).property, (toD y).property, hxy⟩
