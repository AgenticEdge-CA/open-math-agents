import OMAStatements.S_mo_503992

open OMA.S_mo_503992 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  let a : Series := HahnSeries.single (-1 : ℤ) 1
  have ha : a ≠ 0 := by
    intro hz
    have := congrArg (fun s : Series => s.coeff (-1)) hz
    simp [a] at this
  have hf : atInfinity 1 (X (0 : Fin 2) : Bivariate) =
      Polynomial.C a * ∏ i : Fin 0, (Polynomial.X - Polynomial.C (Fin.elim0 i : Series)) := by
    simp [atInfinity, a]
  obtain ⟨p, q, hpq, hdegree⟩ :=
    h 1 0 (X 0) a Fin.elim0 (by decide) ha hf
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hx : weightedTotalDegree' (![0, 1] : Fin 2 → ℕ) (X (0 : Fin 2) : Bivariate) =
      (0 : WithBot ℕ) := by
    simp [weightedTotalDegree', support_X, Finsupp.weight_apply]
  have hq : q = 0 := by
    by_contra hne
    rw [hx, weightedTotalDegree_coe _ _ hne] at hdegree
    have hd : (↑(weightedTotalDegree (![0, 1] : Fin 2 → ℕ) q) : WithBot ℕ) +
        (↑(2 : ℕ) : WithBot ℕ) ≤ (↑(0 : ℕ) : WithBot ℕ) := hdegree
    have hnat : weightedTotalDegree (![0, 1] : Fin 2 → ℕ) q + 2 ≤ 0 :=
      WithBot.coe_le_coe.mp hd
    omega
  rw [hq, add_zero] at hpq
  let e : Bivariate →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 0]
  have hs : (Polynomial.X : Polynomial ℂ) = (e p) ^ 2 := by
    simpa [e] using congrArg e hpq
  have hd := congrArg Polynomial.natDegree hs
  rw [Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd
  omega
