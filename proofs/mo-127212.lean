import OMAStatements.S_mo_127212

open OMA.S_mo_127212 MvPolynomial
open scoped nonZeroDivisors

private theorem fiberOnto (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective (f := Int.castRingHom (ZMod p)) (ZMod.intCast_surjective (n := p))

private theorem fiberKer (P : Ideal ZXY) (p : ℕ) [CharP (ZXY ⧸ P) p] :
    RingHom.ker (toFiber p) ≤ P := by
  rw [toFiber, MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_le_iff_le_comap,
    Ideal.span_singleton_le_iff_mem]
  change C (p : ℤ) ∈ P
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_natCast] using (CharP.cast_eq_zero (ZXY ⧸ P) p)

private theorem fiberBack (P : Ideal ZXY) (p : ℕ) [CharP (ZXY ⧸ P) p] :
    (P.map (toFiber p)).comap (toFiber p) = P := by
  rw [Ideal.comap_map_of_surjective _ (fiberOnto p), ← RingHom.ker_eq_comap_bot,
    sup_of_le_left (fiberKer P p)]

private theorem genericLift (P : Ideal ZXY) (h : P.IsPrime) [CharZero (ZXY ⧸ P)] :
    ∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P := by
  let : Algebra ZXY (MvPolynomial (Fin 2) ℚ) := MvPolynomial.algebraMvPolynomial
  let M := (nonZeroDivisors ℤ).map (C (σ := Fin 2)).toMonoidHom
  let _ : IsLocalization M (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  have hd : Disjoint (M : Set ZXY) (P : Set ZXY) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hm
    have hz' := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    change Ideal.Quotient.mk P (C z) = 0 at hz'
    rw [show C (σ := Fin 2) z = (z : ZXY) by simp, map_intCast, Int.cast_eq_zero] at hz'
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hz) hz'
  exact ⟨P.map toGeneric, IsLocalization.isPrime_of_isPrime_disjoint M _ P h hd,
    IsLocalization.under_map_of_isPrime_disjoint M _ h hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  classical
  constructor
  · intro P
    constructor
    · intro h
      obtain ⟨p, hp⟩ := CharP.exists (ZXY ⧸ P)
      rcases CharP.char_is_prime_or_zero (ZXY ⧸ P) p with hprime | rfl
      · exact Or.inr ⟨p, hprime, _, Ideal.map_isPrime_of_surjective (fiberOnto p) (fiberKer P p),
          fiberBack P p⟩
      · let : CharZero (ZXY ⧸ P) := CharP.charP_to_charZero _
        exact Or.inl (genericLift P h)
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩)
      · exact Ideal.comap_isPrime _ _
      · exact Ideal.comap_isPrime _ _
  · intro I _ P
    constructor
    · rintro ⟨hle, hmax⟩
      let := Ideal.Quotient.field P
      obtain ⟨p, hp⟩ := CharP.exists (ZXY ⧸ P)
      have prime : p.Prime := (CharP.char_is_prime_or_zero (ZXY ⧸ P) p).resolve_right (by
        rintro rfl
        let : CharZero (ZXY ⧸ P) := CharP.charP_to_charZero _
        let : Module.Finite ℤ (ZXY ⧸ P) :=
          Module.Finite.of_surjective ((Ideal.Quotient.factor hle).toIntAlgHom.toLinearMap)
            (Ideal.Quotient.factor_surjective hle)
        exact Int.not_isField (isField_of_isIntegral_of_isField
          (FaithfulSMul.algebraMap_injective ℤ (ZXY ⧸ P)) (Field.toIsField _)))
      exact ⟨p, prime, _, Ideal.IsMaximal.map_of_surjective_of_ker_le (fiberOnto p) (fiberKer P p),
        Ideal.map_mono hle, fiberBack P p⟩
    · rintro ⟨p, _, J, hJ, hle, rfl⟩
      exact ⟨Ideal.map_le_iff_le_comap.mp hle, Ideal.comap_isMaximal_of_surjective _ (fiberOnto p)⟩
