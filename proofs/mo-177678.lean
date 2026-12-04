import OMAStatements.S_mo_177678

namespace OMA.S_mo_177678

open FreeAbelianGroup

private theorem extendFromRange {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (f : A →+ Additive ℂˣ) (hf : j.ker ≤ f.ker) :
    ∃ g : B →+ Additive ℂˣ, ∀ x, g (j x) = f x := by
  have roots (n : ℕ) (hn : n ≠ 0) :
      Function.Surjective (fun u : Additive ℂˣ => n • u) := by
    intro u
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have hz₀ : z ≠ 0 := by
      intro h
      exact u.toMul.ne_zero (by simpa [h, zero_pow hn] using hz.symm)
    refine ⟨Additive.ofMul (Units.mk0 z hz₀), ?_⟩
    change (Units.mk0 z hz₀ : ℂˣ) ^ n = u.toMul
    apply Units.ext
    simpa using hz
  let : DivisibleBy (Additive ℂˣ) ℕ :=
    divisibleByOfSMulRightSurj (Additive ℂˣ) ℕ (fun {n} hn => roots n hn)
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have hr : j.rangeRestrict.ker ≤ f.ker := by
    intro x hx
    apply hf
    exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
  let fr := j.rangeRestrict.liftOfSurjective j.rangeRestrict_surjective ⟨f, hr⟩
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).injective.out
    j.range.subtype.toIntLinearMap Subtype.val_injective fr.toIntLinearMap
  refine ⟨g.toAddMonoidHom, fun x => ?_⟩
  change g (j x) = f x
  exact (hg (j.rangeRestrict x)).trans (by simp [fr])

private theorem cocycleOfHom {G : Type} [Group G]
    (f : (FreeAbelianGroup (G × G) ⧸ relations G) →+ Additive ℂˣ) :
    Cocycle (fun p => f (QuotientAddGroup.mk' (relations G) (of p))) := by
  intro x y z
  let r := of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))
  have hr : r ∈ relations G :=
    AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
  have hq : QuotientAddGroup.mk' (relations G) r = 0 :=
    (QuotientAddGroup.eq_zero_iff r).mpr hr
  have h := congrArg f hq
  simpa only [r, map_sub, map_add, map_zero, sub_eq_zero] using h

private theorem homOfCocycle {G : Type} [Group G] {a : G × G → Additive ℂˣ}
    (ha : Cocycle a) :
    ∃ f : (FreeAbelianGroup (G × G) ⧸ relations G) →+ Additive ℂˣ,
      ∀ p, f (QuotientAddGroup.mk' (relations G) (of p)) = a p := by
  have hk : relations G ≤ (lift a).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, y, z, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    simpa only [map_sub, map_add, lift_apply_of, sub_eq_zero] using ha x y z
  refine ⟨QuotientAddGroup.lift (relations G) (lift a) hk, ?_⟩
  intro p
  simp

end OMA.S_mo_177678

open OMA.S_mo_177678 FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  classical
  intro G _ _ K b _
  dsimp only
  let q := QuotientAddGroup.mk' (relations G)
  let i := FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G))
  change (q.comp i).ker ≤ (lift b).ker ↔ _
  constructor
  · intro h
    obtain ⟨f, hf⟩ := extendFromRange (q.comp i) (lift b) h
    refine ⟨fun p => f (q (of p)), cocycleOfHom f, fun _ => 0, ?_⟩
    intro x y
    have hb := hf (of (x, y))
    simpa [i, AddMonoidHom.comp_apply] using sub_eq_zero.mpr hb
  · rintro ⟨a, ha, c, hc⟩
    let d : G → Additive ℂˣ := fun x => if hx : x ∈ K then c ⟨x, hx⟩ else 0
    have hd (x : K) : d x = c x := dif_pos x.property
    let delta : G × G → Additive ℂˣ := fun p => d p.1 + d p.2 - d (p.1 * p.2)
    have hdelta : Cocycle delta := by
      intro x y z
      dsimp only [delta]
      rw [mul_assoc]
      abel
    let a' : G × G → Additive ℂˣ := fun p => a p - delta p
    have ha' : Cocycle a' := by
      intro x y z
      simp only [a', sub_add_sub_comm, ha x y z, hdelta x y z]
    obtain ⟨f, hf⟩ := homOfCocycle ha'
    have hcomp : f.comp (q.comp i) = lift b := by
      apply FreeAbelianGroup.lift_ext
      rintro ⟨x, y⟩
      have hi : i (of (x, y)) = of ((x : G), (y : G)) := by simp [i]
      change f (q (i (of (x, y)))) = lift b (of (x, y))
      rw [hi, lift_apply_of]
      refine (hf ((x : G), (y : G))).trans ?_
      change a ((x : G), (y : G)) - (d x + d y - d (↑(x * y) : G)) = b (x, y)
      rw [hd x, hd y, hd (x * y), ← hc x y, sub_sub_cancel]
    intro x hx
    have hx₀ : (q.comp i) x = 0 := AddMonoidHom.mem_ker.mp hx
    exact AddMonoidHom.mem_ker.mpr <| by
      rw [← hcomp, AddMonoidHom.comp_apply, hx₀, map_zero]
