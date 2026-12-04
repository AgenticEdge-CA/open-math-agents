import OMAStatements.S_mo_63828

-- Problem: Ideal membership
-- Upstream: formal-conjectures statements/mo-63828.lean:0 (declaration OMA.S_mo_63828.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.
--
-- Idea: evaluate at points of the algebraic closure whose coordinates are roots of unity
-- of order dividing q - 2 (they kill the generators of the ideal).  At such a point x,
-- Frobenius gives det(x - B)^q = det(x^(2) - B) (entrywise square), so membership would force
-- the nonzero low-degree polynomial
--   prod det(X - A_i) * prod (det(X^(2) - B_i) - det(X - B_i))
-- to vanish on a large grid, contradicting the combinatorial Nullstellensatz.

open MvPolynomial

namespace OMA.Sol63828

/-- `det (X^e - M)` with the entrywise `e`-th power of the generic matrix. -/
noncomputable def D {K : Type} [Field K] {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n × Fin n) K :=
  Matrix.det (Matrix.of fun i j => X (i, j) ^ e - C (M i j))

lemma eval_D {K : Type} [Field K] {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (x : Fin n × Fin n → K) :
    eval x (D e M) = Matrix.det (Matrix.of fun i j => x (i, j) ^ e - M i j) := by
  unfold D
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

lemma totalDegree_D_le {K : Type} [Field K] {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    (D e M).totalDegree ≤ n * e := by
  unfold D
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin n) K).totalDegree = 0 := by
    have : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin n) K)
        = C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) := by simp
    rw [this, totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ e fun i _ => ?_).trans ?_
  · simp only [Matrix.of_apply]
    refine (totalDegree_sub _ _).trans ?_
    simp [totalDegree_X_pow]
  · simp

lemma D_one_ne_zero {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    D 1 M ≠ 0 := by
  intro h
  have h2 : eval (fun ij : Fin n × Fin n => M ij.1 ij.2 + if ij.1 = ij.2 then 1 else 0) (D 1 M)
      = Matrix.det (1 : Matrix (Fin n) (Fin n) K) := by
    rw [eval_D]
    congr 1
    ext i j
    simp [Matrix.one_apply]
  rw [h, map_zero, Matrix.det_one] at h2
  exact zero_ne_one h2

lemma D_two_sub_ne_zero {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) K) : D 2 M - D 1 M ≠ 0 := by
  intro h
  let φ : MvPolynomial (Fin n × Fin n) K →ₐ[K] Polynomial K :=
    aeval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (Polynomial.X : Polynomial K) else 0)
  have e1 : φ (D 1 M) = M.charpoly := by
    unfold D Matrix.charpoly
    rw [AlgHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [φ, Matrix.charmatrix_apply, hij]
  have e2 : φ (D 2 M) = Polynomial.expand K 2 M.charpoly := by
    unfold D Matrix.charpoly
    rw [AlgHom.map_det, AlgHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [φ, Matrix.charmatrix_apply, hij]
  have e3 : φ (D 2 M) = φ (D 1 M) := by
    have := congrArg φ h
    rwa [map_sub, map_zero, sub_eq_zero] at this
  rw [e1, e2] at e3
  have e4 := congrArg Polynomial.natDegree e3
  rw [Polynomial.natDegree_expand, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at e4
  omega

lemma aeval_d {F : Type} [Field F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (x : Fin n × Fin n → K) :
    aeval x (OMA.S_mo_63828.d A) = eval x (D 1 (A.map (algebraMap F K))) := by
  rw [eval_D]
  unfold OMA.S_mo_63828.d
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

lemma frob_D {F : Type} [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) F) (x : Fin n × Fin n → K)
    (hx : ∀ ij, x ij ^ (Fintype.card F - 1) = x ij) :
    eval x (D 1 (B.map (algebraMap F K))) ^ Fintype.card F
      = eval x (D 2 (B.map (algebraMap F K))) := by
  have key : ∀ (a : K) (b : F), a ^ (Fintype.card F - 1) = a →
      FiniteField.frobeniusAlgHom F K (a ^ 1 - algebraMap F K b) = a ^ 2 - algebraMap F K b := by
    intro a b ha
    rw [map_sub, AlgHom.commutes, pow_one]
    congr 1
    show a ^ Fintype.card F = a ^ 2
    have hq1 : Fintype.card F - 1 + 1 = Fintype.card F := Nat.sub_add_cancel Fintype.card_pos
    calc a ^ Fintype.card F = a ^ (Fintype.card F - 1 + 1) := by rw [hq1]
      _ = a ^ (Fintype.card F - 1) * a := pow_succ _ _
      _ = a * a := by rw [ha]
      _ = a ^ 2 := (sq a).symm
  rw [eval_D, eval_D]
  show FiniteField.frobeniusAlgHom F K _ = _
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simpa using key (x (i, j)) (B i j) (hx (i, j))

lemma exists_order (F : Type) [Field F] [Fintype F] (K : Type) [Field K] [Algebra F K]
    (d : ℕ) (hq : 2 * d + 4 < Fintype.card F) :
    ∃ m : ℕ, d < m ∧ m ∣ Fintype.card F - 2 ∧ (m : K) ≠ 0 := by
  have hq0 : ((Fintype.card F : ℕ) : K) = 0 := by
    have h := FiniteField.cast_card_eq_zero F
    rw [← map_natCast (algebraMap F K), h, map_zero]
  by_cases h2 : (2 : K) = 0
  · have h2F : (2 : F) = 0 := by
      apply (algebraMap F K).injective
      rw [map_ofNat, map_zero]
      exact h2
    have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2F
    obtain ⟨k, -, hk⟩ := FiniteField.card F 2
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k : ℕ) = k' + 2 := by
      refine ⟨(k : ℕ) - 2, ?_⟩
      have hk2 : 2 ≤ (k : ℕ) := by
        by_contra hlt
        have hle : (k : ℕ) ≤ 1 := by omega
        have : (2 : ℕ) ^ (k : ℕ) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
        omega
      omega
    have hq4 : Fintype.card F = 4 * 2 ^ k' := by
      rw [hk, hk', pow_add]
      ring
    have hpos : 0 < 2 ^ k' := Nat.pos_of_ne_zero (by positivity)
    refine ⟨2 * 2 ^ k' - 1, by omega, ⟨2, by omega⟩, ?_⟩
    have hc : ((2 * 2 ^ k' - 1 : ℕ) : K) + 1 = 0 := by
      have : ((2 * 2 ^ k' - 1 : ℕ) : K) + 1 = ((2 * 2 ^ k' - 1 + 1 : ℕ) : K) := by
        push_cast
        ring
      rw [this, Nat.sub_add_cancel (by omega)]
      push_cast
      rw [h2, zero_mul]
    intro h0
    rw [h0, zero_add] at hc
    exact one_ne_zero hc
  · refine ⟨Fintype.card F - 2, by omega, dvd_rfl, ?_⟩
    rw [Nat.cast_sub (by omega), hq0]
    simpa using h2

end OMA.Sol63828

open OMA.Sol63828 in
theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  intro t
  refine ⟨12 * (t * t) + 10, ?_⟩
  intro F _ _ hq A B _ hmem
  obtain ⟨m, hdm, hmdvd, hmK⟩ :=
    exists_order F (AlgebraicClosure F) (6 * (t * t)) (by omega)
  have : NeZero (m : AlgebraicClosure F) := ⟨hmK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) m
  have hcard := hζ.card_nthRootsFinset
  have hm0 : 0 < m := by omega
  have hS : ∀ y ∈ Polynomial.nthRootsFinset m (1 : AlgebraicClosure F),
      y ^ (Fintype.card F - 1) = y := by
    intro y hy
    have hy1 : y ^ m = 1 := (Polynomial.mem_nthRootsFinset hm0 _).1 hy
    obtain ⟨c, hc⟩ := hmdvd
    have he : Fintype.card F - 1 = m * c + 1 := by omega
    rw [he, pow_succ, pow_mul, hy1, one_pow, one_mul]
  let G : MvPolynomial (Fin (2 * t) × Fin (2 * t)) (AlgebraicClosure F) :=
    (∏ i, D 1 ((A i).map (algebraMap F (AlgebraicClosure F)))) *
      ∏ i, (D 2 ((B i).map (algebraMap F (AlgebraicClosure F)))
        - D 1 ((B i).map (algebraMap F (AlgebraicClosure F))))
  have hG0 : G ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D_one_ne_zero _)
      (Finset.prod_ne_zero_iff.2 fun i _ => D_two_sub_ne_zero ?_ _)
    have := i.pos
    omega
  have hdeg : G.totalDegree ≤ 6 * (t * t) := by
    have ha : (∏ i, D 1 ((A i).map (algebraMap F (AlgebraicClosure F)))).totalDegree
        ≤ t * (2 * t * 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => totalDegree_D_le 1 _).trans ?_
      simp
    have hb : (∏ i, (D 2 ((B i).map (algebraMap F (AlgebraicClosure F)))
        - D 1 ((B i).map (algebraMap F (AlgebraicClosure F))))).totalDegree
        ≤ t * (2 * t * 2) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * t * 2) fun i _ => ?_).trans ?_
      · exact (totalDegree_sub _ _).trans
          (max_le (totalDegree_D_le 2 _) ((totalDegree_D_le 1 _).trans (by omega)))
      · simp
    have hmul := totalDegree_mul
      (∏ i, D 1 ((A i).map (algebraMap F (AlgebraicClosure F))))
      (∏ i, (D 2 ((B i).map (algebraMap F (AlgebraicClosure F)))
        - D 1 ((B i).map (algebraMap F (AlgebraicClosure F)))))
    have e : t * (2 * t * 1) + t * (2 * t * 2) = 6 * (t * t) := by ring
    exact hmul.trans ((add_le_add ha hb).trans e.le)
  apply hG0
  apply eq_zero_of_eval_zero_at_prod_finset G
    (fun _ => Polynomial.nthRootsFinset m (1 : AlgebraicClosure F))
  · intro v
    rw [hcard]
    exact lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans hdeg) hdm
  · intro x hx
    have hxq : ∀ ij, x ij ^ (Fintype.card F - 1) = x ij := fun ij => hS _ (hx ij)
    have hle : OMA.S_mo_63828.I F (2 * t) ≤ RingHom.ker (aeval x :
        MvPolynomial (Fin (2 * t) × Fin (2 * t)) F →ₐ[F] AlgebraicClosure F) := by
      unfold OMA.S_mo_63828.I
      rw [Ideal.span_le]
      rintro _ ⟨ij, rfl⟩
      simp [RingHom.mem_ker, hxq]
    have hker := RingHom.mem_ker.1 (hle hmem)
    rw [map_mul, map_prod, map_prod] at hker
    show eval x ((∏ i, D 1 ((A i).map (algebraMap F (AlgebraicClosure F)))) *
      ∏ i, (D 2 ((B i).map (algebraMap F (AlgebraicClosure F)))
        - D 1 ((B i).map (algebraMap F (AlgebraicClosure F))))) = 0
    rw [map_mul, map_prod, map_prod]
    rcases mul_eq_zero.1 hker with h | h
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
      rw [aeval_d] at hi
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) hi) _
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
      rw [map_sub, map_pow, map_one, sub_eq_zero, aeval_d] at hi
      have hfr := frob_D (B i) x hxq
      have hq1 : Fintype.card F - 1 + 1 = Fintype.card F :=
        Nat.sub_add_cancel Fintype.card_pos
      rw [← hq1, pow_succ, hi, one_mul] at hfr
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [map_sub, ← hfr, sub_self]
