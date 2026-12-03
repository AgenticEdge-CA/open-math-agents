import OMAStatements.S_mo_78906

open OMA.S_mo_78906 MvPolynomial

private lemma block_at {n : ℕ} (B : Finset (Fin n)) (i : Fin n) :
    blockDegree B (some i) = if i ∈ B then 1 else 0 := by
  classical
  simp [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

private lemma degree_matches {n : ℕ} (P : Finset (Finset (Fin n))) (a : ℕ) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔
      P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1 := by
  classical
  have marker : (∑ B ∈ P, blockDegree B) none = P.card := by
    simp [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have occ (i : Fin n) : (∑ B ∈ P, blockDegree B) (some i) =
      (P.filter (fun B => i ∈ B)).card := by
    simp only [Finsupp.finsetSum_apply, block_at, Finset.card_filter]
  have tmark : targetDegree a n none = a := by
    simp [targetDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have tocc (i : Fin n) : targetDegree a n (some i) = 1 := by
    simp [targetDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  constructor
  · intro h
    exact ⟨marker.symm.trans ((DFunLike.congr_fun h none).trans tmark), fun i =>
      (occ i).symm.trans ((DFunLike.congr_fun h (some i)).trans (tocc i))⟩
  · rintro ⟨hm, ho⟩
    apply Finsupp.ext
    intro x
    cases x with
    | none => exact marker.trans (hm.trans tmark.symm)
    | some i => exact (occ i).trans ((ho i).trans (tocc i).symm)

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  classical
  intro a b _ _
  rw [generatingPolynomial, Finset.prod_one_add, coeff_sum, partitions, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro P _
  simp only [← monomial_sum_one, coeff_monomial, degree_matches]
