import OMAStatements.S_mo_436975

-- Problem: Determinantal variety
-- Upstream: formal-conjectures statements/mo-436975.lean:0 (declaration OMA.S_mo_436975.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  -- coefficients below n - r vanish iff X ^ (n - r) divides the characteristic polynomial
  rw [← Polynomial.X_pow_dvd_iff]
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hX : (X : ℂ[X]) = X - C 0 := by simp
  rw [hX, ← Polynomial.le_rootMultiplicity_iff hne, ← Polynomial.count_roots,
    hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  -- rank counts the nonzero eigenvalues
  have hrank := hA.rank_eq_card_non_zero_eigs
  have hsplit : Fintype.card {i // hA.eigenvalues i ≠ 0}
      + (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card = n := by
    have h1 : Fintype.card {i // hA.eigenvalues i ≠ 0}
        = Fintype.card (Fin n) - Fintype.card {i // hA.eigenvalues i = 0} :=
      Fintype.card_subtype_compl (fun i => hA.eigenvalues i = 0)
    have h2 : Fintype.card {i // hA.eigenvalues i = 0}
        = (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card :=
      Fintype.card_subtype (fun i => hA.eigenvalues i = 0)
    have h3 : Fintype.card {i // hA.eigenvalues i = 0} ≤ Fintype.card (Fin n) :=
      Fintype.card_subtype_le _
    rw [Fintype.card_fin] at h1 h3
    omega
  have hcount : (Multiset.filter (fun i => (0 : ℂ) = (RCLike.ofReal ∘ hA.eigenvalues) i)
      (Finset.univ : Finset (Fin n)).val).card
      = (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card := by
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro i _
    constructor
    · intro h
      exact (Complex.ofReal_eq_zero.mp h.symm)
    · intro h
      simp [h]
  rw [hcount]
  omega
