import OMAStatements.S_mo_511454

open MonoidAlgebra Bialgebra
open scoped TensorProduct
open OMA.S_mo_511454

namespace KleinExample
noncomputable section

private abbrev C := Multiplicative (ZMod 2)
private abbrev G := C × C
private abbrev H := MonoidAlgebra ℂ G

private def twist : H ≃+* H :=
  (mapRingEquiv G (starRingAut : ℂ ≃+* ℂ)).trans (mapDomainRingEquiv ℂ MulEquiv.prodComm)

private lemma twist_single (g : G) (z : ℂ) :
    twist (single g z) = single g.swap (star z) := by simp [twist]

local instance twistedStar : StarRing H where
  star := twist
  star_involutive x := by
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single g z => simp [twist_single]
  star_mul x y := by rw [map_mul, mul_comm]
  star_add := twist.map_add

private lemma star_basis (g : G) (z : ℂ) :
    star (single g z : H) = single g.swap (star z) := twist_single g z

local instance twistedModule : StarModule ℂ H where
  star_smul r x := by
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => simp [smul_add, hx, hy]
    | single g z => simp [smul_single, star_basis]

private lemma delta (g : G) (z : ℂ) :
    comulAlgHom ℂ H (single g z) = single g 1 ⊗ₜ[ℂ] single g z := by simp

private lemma kac : IsKacAlgebra H := by
  constructor
  · exact Module.Finite.equiv (coeffLinearEquiv ℂ).symm
  · intro x
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | single g z => simp only [star_basis, delta, TensorProduct.star_tmul, star_one]

private def incl : MonoidAlgebra ℂ C →ₐ[ℂ] H :=
  mapDomainAlgHom ℂ ℂ (MonoidHom.inl C C)

private lemma incl_single (c : C) (z : ℂ) :
    incl (single c z) = single (c, 1) z := by simp [incl]

private lemma coideal : IsLeftCoidealSubalgebra incl.range := by
  rintro _ ⟨x, rfl⟩
  induction x using induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb]⟩
  | single c z =>
    refine ⟨single (c, 1) 1 ⊗ₜ[ℂ] incl.rangeRestrict (single c z), ?_⟩
    simp [incl_single]

private def u : C := Multiplicative.ofAdd 1

private lemma outside (x : MonoidAlgebra ℂ C) : (incl x).coeff (1, u) = 0 := by
  have hu : (1 : C) ≠ u := by decide
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single c z => simp [incl_single, hu]

end
end KleinExample

open KleinExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro h
  let : StarRing H := twistedStar
  let : StarModule ℂ H := twistedModule
  have hm : single (u, 1) (1 : ℂ) ∈ incl.range :=
    ⟨single u 1, incl_single u 1⟩
  obtain ⟨x, hx⟩ := h H kac incl.range coideal _ hm
  have hz := outside x
  change incl x = star (single (u, 1) (1 : ℂ)) at hx
  rw [hx, star_basis] at hz
  simp at hz
