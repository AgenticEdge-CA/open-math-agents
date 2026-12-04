import OMAStatements.S_mo_409036

open scoped BigOperators
open OMA.S_mo_409036

namespace OMA

private theorem subsetMonomial {G : Type} [AddCommGroup G] (s : Finset G) :
    (∏ x ∈ s, Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))) =
      Polynomial.monomial s.card (AddMonoidAlgebra.single (∑ x ∈ s, x) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← AddMonoidAlgebra.one_def]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single, Finset.card_insert_of_notMem hx, Finset.sum_insert hx,
      one_mul, Nat.add_comm 1]

private theorem finiteTriples (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  let s := (Finset.univ : Finset G).powersetCard k
  have hcoeff : (generating (G := G)).coeff k =
      ∑ a ∈ s, AddMonoidAlgebra.single (∑ x ∈ a, x) 1 := by
    let m (x : G) := Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))
    have hexpand : generating (G := G) =
        ∑ a ∈ (Finset.univ : Finset G).powerset, ∏ x ∈ a, m x := by
      calc
        generating (G := G) = ∏ x : G, (m x + 1) :=
          Finset.prod_congr rfl (fun x _ => add_comm 1 (m x))
        _ = _ := by
          simpa only [Finset.prod_const_one, mul_one] using
            (Finset.prod_add m (fun _ => (1 : Polynomial (AddMonoidAlgebra ℕ G))) Finset.univ)
    rw [hexpand]
    simp only [m, subsetMonomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      s, Finset.powersetCard_eq_filter, Finset.sum_filter]
  let t := (s ×ˢ (s ×ˢ s)).filter fun p => total p = 0
  have ht (p : Finset G × Finset G × Finset G) :
      p ∈ t ↔ p.1.card = k ∧ p.2.1.card = k ∧ p.2.2.card = k ∧ total p = 0 := by
    simp [t, s, Finset.mem_powersetCard, and_assoc]
  have hcard : Nat.card (Triples G k) = t.card :=
    (@Nat.card_eq_fintype_card (Triples G k) (Fintype.ofFinset t ht)).trans
      (Fintype.card_ofFinset t ht)
  rw [hcard, hcoeff]
  calc
    t.card = ∑ p ∈ s ×ˢ (s ×ˢ s), if total p = 0 then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [t]
    _ = _ := by
      simp only [Finset.sum_product, pow_succ, pow_zero, one_mul, mul_one, Finset.sum_mul,
        Finset.mul_sum, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, total,
        add_left_comm, add_comm]

private theorem infiniteTriples (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  cases k with
  | zero =>
    change Cardinal.mk (Triples G 0) = 1
    let : Unique (Triples G 0) :=
      { default := ⟨(∅, ∅, ∅), by simp [total]⟩
        uniq := by
          rintro ⟨⟨a, b, c⟩, ha, hb, hc, _⟩
          have ea : a = ∅ := Finset.card_eq_zero.mp ha
          have eb : b = ∅ := Finset.card_eq_zero.mp hb
          have ec : c = ∅ := Finset.card_eq_zero.mp hc
          exact Subtype.ext (by subst a; subst b; subst c; rfl) }
    exact Cardinal.mk_eq_one (Triples G 0)
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false]
    apply le_antisymm
    · calc
        Cardinal.mk (Triples G (n + 1)) ≤ Cardinal.mk (Finset G × Finset G × Finset G) :=
          Cardinal.mk_subtype_le _
        _ = Cardinal.mk G := by
          simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_finset_of_infinite,
            Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G n
      obtain ⟨c, hc⟩ := Infinite.exists_subset_card_eq G (n + 1)
      let d := (∑ x ∈ s, x) + (∑ x ∈ s, x) + (∑ x ∈ c, x)
      let bad := s ∪ s.image (fun x => -x - d)
      let D := ((bad : Set G)ᶜ : Set G)
      rw [← Cardinal.mk_compl_finset_of_infinite bad]
      let f (x : D) : Triples G (n + 1) := by
        have hx : (x : G) ∉ bad := x.property
        have h₁ : (x : G) ∉ s := fun h => hx (Finset.mem_union_left _ h)
        have h₂ : -(x : G) - d ∉ s := by
          intro h
          apply hx
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨_, h, by abel⟩
        refine ⟨(insert (x : G) s, insert (-(x : G) - d) s, c), ?_⟩
        refine ⟨by simp [Finset.card_insert_of_notMem h₁, hs],
          by simp [Finset.card_insert_of_notMem h₂, hs], hc, ?_⟩
        simp only [total, Finset.sum_insert h₁, Finset.sum_insert h₂, d]
        abel
      apply Cardinal.mk_le_of_injective (f := f)
      intro x y h
      apply Subtype.ext
      have heq : insert (x : G) s = insert (y : G) s :=
        congrArg (fun p : Triples G (n + 1) => p.val.1) h
      have hx : (x : G) ∉ bad := x.property
      have hm : (x : G) ∈ insert (y : G) s := heq ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hm).resolve_right (fun h => hx (Finset.mem_union_left _ h))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
  exact ⟨OMA.finiteTriples, OMA.infiniteTriples⟩
