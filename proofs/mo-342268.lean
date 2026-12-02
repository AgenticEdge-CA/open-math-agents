import OMAStatements.S_mo_342268
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

theorem OMA.solution : type_of% @OMA.S_mo_342268.main := by
  intro N _ χ
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  let exponent := hω.autToPow ℚ
  refine ⟨χ.comp exponent, ?_, ?_⟩
  · intro ζ hζ σ a ha
    have hωσ : ω ^ (exponent σ : ZMod N).val = σ ω := hω.autToPow_spec ℚ σ
    obtain ⟨k, _, hk⟩ := hω.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hζσ : ζ ^ (exponent σ : ZMod N).val = σ ζ := by
      rw [← hk, map_pow, ← hωσ, ← pow_mul, ← pow_mul, Nat.mul_comm]
    have he : exponent σ = a := by
      apply Units.ext
      apply ZMod.val_injective N
      exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hζσ.trans ha)
    change χ (exponent σ) = χ a
    rw [he]
  · intro ρ hρ
    apply MonoidHom.ext
    intro σ
    exact hρ ω hω σ (exponent σ) (hω.autToPow_spec ℚ σ).symm
