import OMAStatements.S_arxiv_2109_04938

open OMA.S_arxiv_2109_04938
open scoped ComplexConjugate

private theorem residue_neg_one_conjugates (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) :
    e (residueAut n K (-1) x) = conj (e x) := by
  let ζ := IsCyclotomicExtension.zeta n.succ ℚ K
  have hζ : IsPrimitiveRoot ζ n.succ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  let a : (ZMod n.succ)ˣ := -1
  have hdiv : n.succ ∣ (a : ZMod n.succ).val + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, ZMod.natCast_val, Nat.cast_one]
    simp [a]
  have ha : residueAut n K a ζ = ζ ^ (a : ZMod n.succ).val := by
    change (IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))).symm a ζ = _
    rw [IsCyclotomicExtension.autEquivPow_symm_apply]
    let hη := hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
    change (hζ.powerBasis ℚ).equivOfMinpoly (hη.powerBasis ℚ) _ ζ = _
    calc
      _ = (hζ.powerBasis ℚ).equivOfMinpoly (hη.powerBasis ℚ) _
          (hζ.powerBasis ℚ).gen := congrArg _ (hζ.powerBasis_gen ℚ).symm
      _ = (hη.powerBasis ℚ).gen := PowerBasis.equivOfMinpoly_gen _ _ _
      _ = _ := hη.powerBasis_gen ℚ
  have hinv : residueAut n K a ζ = ζ⁻¹ := by
    rw [ha]
    apply (mul_eq_one_iff_eq_inv₀ (hζ.ne_zero (Nat.succ_ne_zero n))).mp
    rw [← pow_succ]
    exact (hζ.pow_eq_one_iff_dvd _).mpr hdiv
  have hpow : (e ζ) ^ n.succ = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  let c : ℂ →ₐ[ℚ] ℂ := Complex.conjAe.toAlgHom.restrictScalars ℚ
  have he : e.comp (residueAut n K a).toAlgHom = c.comp e := by
    apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
    intro y hy
    have hy' : y = ζ := hy
    subst y
    change e (residueAut n K a ζ) = conj (e ζ)
    rw [hinv, map_inv₀]
    exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow (Nat.succ_ne_zero n))
  exact DFunLike.congr_fun he x

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  have hfixed (g : G) :
      residueAut n K (-1) (χ g) = χ g ↔ (ρ.character g).im = 0 := by
    refine e.injective.eq_iff.symm.trans ?_
    change e (residueAut n K (-1) (χ g)) = e (χ g) ↔ _
    rw [residue_neg_one_conjugates, hχ]
    constructor
    · intro h
      have him := congrArg Complex.im h
      rw [Complex.conj_im] at him
      linarith
    · intro h
      apply Complex.ext
      · exact Complex.conj_re _
      · rw [Complex.conj_im, h, neg_zero]
  constructor
  · change (∀ g, (ρ.character g).im = 0) ↔ ∀ g, residueAut n K (-1) (χ g) = χ g
    exact forall_congr' fun g => (hfixed g).symm
  · have hone : (1 : (ZMod n.succ)ˣ) ∈ definingResidues n χ := by
      change ∀ g, residueAut n K 1 (χ g) = χ g
      intro g
      rw [map_one]
      rfl
    constructor
    · intro h u hu
      change ∀ g, residueAut n K (-u) (χ g) = χ g
      intro g
      have hneg : (-1 : (ZMod n.succ)ˣ) * u = -u := by
        apply Units.ext
        simp
      rw [← hneg, map_mul]
      change residueAut n K (-1) (residueAut n K u (χ g)) = χ g
      rw [hu g, h g]
    · intro h
      exact h 1 hone
