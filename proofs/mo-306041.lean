import OMAStatements.S_mo_306041

open scoped BigOperators
open OMA.S_mo_306041

namespace OMA

variable {F : Type*} [Field F] {n : ℕ}

private noncomputable def evaluate (p : Polynomial F) (x : LaurentSeries F) :
    LaurentSeries F :=
  p.eval₂ HahnSeries.C x

private noncomputable def combination (u : Fin n → F) (x : LaurentSeries F) :
    LaurentSeries F :=
  ∑ i : Fin n, u i • x ^ (i : ℕ)

private theorem constant_mul (r : F) (x : LaurentSeries F) :
    HahnSeries.C r * x = r • x :=
  HahnSeries.single_zero_mul_eq_smul

private theorem scale_mul (r : F) (x y : LaurentSeries F) :
    (r • x) * y = r • (x * y) := by
  simp only [← constant_mul, mul_assoc]

private theorem evaluate_of_degree (p : Polynomial F) (hn : p.natDegree < n)
    (x : LaurentSeries F) :
    evaluate p x = combination (fun i : Fin n => p.coeff i) x := by
  rw [evaluate, Polynomial.eval₂_eq_sum_range' _ hn, ← Fin.sum_univ_eq_sum_range]
  simp only [combination, constant_mul]

private noncomputable def polynomialOf (u : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ)

private theorem evaluate_polynomialOf (u : Fin n → F) (x : LaurentSeries F) :
    evaluate (polynomialOf u) x = combination u x := by
  change Polynomial.eval₂RingHom HahnSeries.C x (polynomialOf u) = _
  simp [polynomialOf, combination]

private noncomputable def rowBasis (F : Type*) [Field F] (n : ℕ) :=
  Pi.basisFun F (Fin n ⊕ Fin n)

private theorem dual_apply (φ : Module.Dual F (Row F n)) (r : Row F n) :
    φ r = ∑ i, r i * φ (rowBasis F n i) := by
  conv_lhs => rw [← (rowBasis F n).sum_repr r]
  simp [rowBasis, map_sum, smul_eq_mul]

private theorem dual_relation (φ : Module.Dual F (Row F n)) (A x : LaurentSeries F)
    (k : ℤ) :
    φ (relationRow n A x k) =
      (combination (fun i => φ (rowBasis F n (Sum.inl i))) x -
        combination (fun i => φ (rowBasis F n (Sum.inr i))) x * A).coeff k := by
  rw [dual_apply]
  simp only [Fintype.sum_sum_type, relationRow,
    Sum.elim_inl, Sum.elim_inr, combination, HahnSeries.coeff_sub, Finset.sum_mul,
    scale_mul, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
  simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm]

private theorem dual_denominator (φ : Module.Dual F (Row F n)) (x : LaurentSeries F)
    (k : ℤ) :
    φ (denominatorRow n x k) =
      (combination (fun i => φ (rowBasis F n (Sum.inr i))) x).coeff k := by
  rw [dual_apply]
  simp [Fintype.sum_sum_type, denominatorRow,
    combination, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

private theorem exists_coeff_ne_zero {x : LaurentSeries F} (hx : x ≠ 0) :
    ∃ k : ℤ, x.coeff k ≠ 0 := by
  by_contra! h
  apply hx
  ext k
  simpa using h k

private theorem not_mem_iff_dual {W : Submodule F (Row F n)} {r : Row F n} :
    r ∉ W ↔ ∃ φ : Module.Dual F (Row F n), φ ∈ W.dualAnnihilator ∧ φ r ≠ 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  push Not
  rfl

private theorem condition_mono {m : ℕ} (h : n ≤ m) (A B x y : LaurentSeries F)
    (hn : coefficientCondition n A B x y) : coefficientCondition m A B x y := by
  let restrict : Row F m →ₗ[F] Row F n :=
    LinearMap.funLeft F F (Sum.map (Fin.castLE h) (Fin.castLE h))
  let rows (d : ℕ) := Set.range (relationRow d A x) ∪ Set.range (relationRow d B y)
  have hrel (C z : LaurentSeries F) (j : ℤ) :
      restrict (relationRow m C z j) = relationRow n C z j := by
    funext i
    cases i <;> rfl
  have hspan : Submodule.span F (rows m) ≤ (Submodule.span F (rows n)).comap restrict := by
    apply Submodule.span_le.mpr
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · change restrict (relationRow m A x j) ∈ Submodule.span F (rows n)
      rw [hrel]
      exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)
    · change restrict (relationRow m B y j) ∈ Submodule.span F (rows n)
      rw [hrel]
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hden (z : LaurentSeries F) (j : ℤ) :
      restrict (denominatorRow m z j) = denominatorRow n z j := by
    funext i
    cases i <;> rfl
  rcases hn with ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  exact ⟨⟨k, fun hm => hk (hden x k ▸ hspan hm)⟩,
    ⟨l, fun hm => hl (hden y l ▸ hspan hm)⟩⟩

private theorem test_iff (A B x y : LaurentSeries F) :
    (∃ n : ℕ, coefficientCondition n A B x y) ↔ commonExpansion A B x y := by
  constructor
  · rintro ⟨n, hx, hy⟩
    let W := Submodule.span F
      (Set.range (relationRow n A x) ∪ Set.range (relationRow n B y))
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    obtain ⟨φ, hφ, hφk⟩ := not_mem_iff_dual.mp hk
    obtain ⟨ψ, hψ, hψl⟩ := not_mem_iff_dual.mp hl
    have hBoth : ∃ θ : Module.Dual F (Row F n), θ ∈ W.dualAnnihilator ∧
        θ (denominatorRow n x k) ≠ 0 ∧ θ (denominatorRow n y l) ≠ 0 := by
      by_cases hφl : φ (denominatorRow n y l) = 0
      · by_cases hψk : ψ (denominatorRow n x k) = 0
        · exact ⟨φ + ψ, W.dualAnnihilator.add_mem hφ hψ,
            by simpa [hψk] using hφk, by simpa [hφl] using hψl⟩
        · exact ⟨ψ, hψ, hψk, hψl⟩
      · exact ⟨φ, hφ, hφk, hφl⟩
    obtain ⟨θ, hθ, hθk, hθl⟩ := hBoth
    let p := polynomialOf (fun i => θ (rowBasis F n (Sum.inl i)))
    let q := polynomialOf (fun i => θ (rowBasis F n (Sum.inr i)))
    have hq (z : LaurentSeries F) (j : ℤ) :
        θ (denominatorRow n z j) = (evaluate q z).coeff j := by
      rw [dual_denominator, evaluate_polynomialOf]
    have hrelation (C z : LaurentSeries F)
        (h : ∀ j : ℤ, relationRow n C z j ∈ W) :
        evaluate p z - evaluate q z * C = 0 := by
      ext j
      have hj := (Submodule.mem_dualAnnihilator θ).mp hθ _ (h j)
      rw [dual_relation] at hj
      simpa [p, q, evaluate_polynomialOf] using hj
    rw [hq] at hθk hθl
    have hqx : evaluate q x ≠ 0 := fun h => hθk (by simp [h])
    have hqy : evaluate q y ≠ 0 := fun h => hθl (by simp [h])
    refine ⟨p, q, hqx, hqy, (eq_div_iff hqx).2 ?_, (eq_div_iff hqy).2 ?_⟩
    · rw [mul_comm]
      exact (sub_eq_zero.mp (hrelation A x (fun j =>
        Submodule.subset_span (Or.inl ⟨j, rfl⟩)))).symm
    · rw [mul_comm]
      exact (sub_eq_zero.mp (hrelation B y (fun j =>
        Submodule.subset_span (Or.inr ⟨j, rfl⟩)))).symm
  · rintro ⟨p, q, hpqx, hpqy, hA, hB⟩
    change evaluate q x ≠ 0 at hpqx
    change evaluate q y ≠ 0 at hpqy
    change A = evaluate p x / evaluate q x at hA
    change B = evaluate p y / evaluate q y at hB
    let n := max p.natDegree q.natDegree + 1
    let φ : Module.Dual F (Row F n) :=
      (rowBasis F n).constr F (Sum.elim
        (fun i : Fin n => p.coeff i) (fun i : Fin n => q.coeff i))
    have hp (z : LaurentSeries F) :
        evaluate p z = combination (fun i : Fin n => p.coeff i) z :=
      evaluate_of_degree p (Nat.lt_succ_of_le (le_max_left ..)) z
    have hq (z : LaurentSeries F) :
        evaluate q z = combination (fun i : Fin n => q.coeff i) z :=
      evaluate_of_degree q (Nat.lt_succ_of_le (le_max_right ..)) z
    let W := Submodule.span F
      (Set.range (relationRow n A x) ∪ Set.range (relationRow n B y))
    have hrow (C z : LaurentSeries F) (j : ℤ)
        (h : C * evaluate q z = evaluate p z) : φ (relationRow n C z j) = 0 := by
      rw [dual_relation]
      simp only [φ, Module.Basis.constr_basis, Sum.elim_inl, Sum.elim_inr, ← hp, ← hq,
        ← h, mul_comm C, sub_self, HahnSeries.coeff_zero]
    have hW : W ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact hrow A x j ((eq_div_iff hpqx).1 hA)
      · exact hrow B y j ((eq_div_iff hpqy).1 hB)
    have hout (z : LaurentSeries F) (hz : evaluate q z ≠ 0) :
        ∃ j : ℤ, denominatorRow n z j ∉ W := by
      obtain ⟨j, hj⟩ := exists_coeff_ne_zero hz
      refine ⟨j, fun hm => hj ?_⟩
      have hzj : φ (denominatorRow n z j) = 0 := hW hm
      rw [dual_denominator] at hzj
      simpa only [φ, Module.Basis.constr_basis, Sum.elim_inr, ← hq] using hzj
    exact ⟨n, hout x hpqx, hout y hpqy⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_306041.main := by
  intro F inst
  refine ⟨?_, ?_, ?_⟩
  · intro A B x y n m h hn
    exact OMA.condition_mono h A B x y hn
  · intro A B c
    exact (OMA.test_iff A B _ _).symm
  · intro A B a b c d _
    exact (OMA.test_iff A B _ _).symm
