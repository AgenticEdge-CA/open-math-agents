import OMAStatements.S_mo_222706

namespace OMA.Mo222706Proof

open OMA.S_mo_222706

universe u

private def PairCoefficients (R : Type u) [Ring R] : Prop :=
  ∃ a b c d : R, a * c = 1 ∧ a * d = 0 ∧ b * c = 0 ∧ b * d = 1

private theorem coefficients_iff_split (R : Type u) [Ring R] :
    PairCoefficients R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id := by
  constructor
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩
    let p : R →ₗ[R] R × R := LinearMap.toSpanSingleton R (R × R) (c, d)
    let s : R × R →ₗ[R] R :=
      (LinearMap.toSpanSingleton R R a).coprod (LinearMap.toSpanSingleton R R b)
    refine ⟨p, s, LinearMap.ext fun x => ?_⟩
    apply Prod.ext
    · change (x.1 * a + x.2 * b) * c = x.1
      simp [add_mul, mul_assoc, hac, hbc]
    · change (x.1 * a + x.2 * b) * d = x.2
      simp [add_mul, mul_assoc, had, hbd]
  · rintro ⟨p, s, hs⟩
    have hp (r : R) : p r = r • p 1 := by
      simpa using p.map_smul r (1 : R)
    have h (x : R × R) : s x • p 1 = x := by
      rw [← hp]
      exact LinearMap.congr_fun hs x
    exact ⟨s (1, 0), s (0, 1), (p 1).1, (p 1).2,
      congrArg Prod.fst (h (1, 0)), congrArg Prod.snd (h (1, 0)),
      congrArg Prod.fst (h (0, 1)), congrArg Prod.snd (h (0, 1))⟩

private theorem finite_cyclic_iff_coefficients (R : Type u) [Ring R] :
    AllFiniteCyclic R ↔ PairCoefficients R := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (R × R)
    have generated (x : R × R) : ∃ r : R, r • m = x := by
      apply Submodule.mem_span_singleton.mp
      rw [hm]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := generated (1, 0)
    obtain ⟨b, hb⟩ := generated (0, 1)
    exact ⟨a, b, m.1, m.2, congrArg Prod.fst ha, congrArg Prod.snd ha,
      congrArg Prod.fst hb, congrArg Prod.snd hb⟩
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩ M _ _ _
    classical
    have contained (t : Finset M) :
        ∃ z : M, ∀ x ∈ t, x ∈ Submodule.span R {z} := by
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert y t hy ih =>
        obtain ⟨z, hz⟩ := ih
        let w : M := c • y + d • z
        have hwy : a • w = y := by
          simp [w, smul_add, ← mul_smul, hac, had]
        have hwz : b • w = z := by
          simp [w, smul_add, ← mul_smul, hbc, hbd]
        refine ⟨w, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Submodule.mem_span_singleton.mpr ⟨a, hwy⟩
        · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hz x hx)
          exact Submodule.mem_span_singleton.mpr
            ⟨r * b, by rw [mul_smul, hwz, hr]⟩
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
    obtain ⟨z, hz⟩ := contained t
    refine ⟨z, top_unique ?_⟩
    rw [← ht]
    exact Submodule.span_le.mpr hz

private theorem coefficients_iff_opposite (R : Type u) [Ring R] :
    PairCoefficients R ↔ PairCoefficients Rᵐᵒᵖ := by
  constructor
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩
    exact ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b,
      congrArg MulOpposite.op hac, congrArg MulOpposite.op hbc,
      congrArg MulOpposite.op had, congrArg MulOpposite.op hbd⟩
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩
    exact ⟨MulOpposite.unop c, MulOpposite.unop d, MulOpposite.unop a, MulOpposite.unop b,
      congrArg MulOpposite.unop hac, congrArg MulOpposite.unop hbc,
      congrArg MulOpposite.unop had, congrArg MulOpposite.unop hbd⟩

end OMA.Mo222706Proof

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  open OMA.Mo222706Proof in
  exact ⟨(finite_cyclic_iff_coefficients R).trans (coefficients_iff_split R),
    (finite_cyclic_iff_coefficients R).trans
      ((coefficients_iff_opposite R).trans (finite_cyclic_iff_coefficients Rᵐᵒᵖ).symm)⟩
