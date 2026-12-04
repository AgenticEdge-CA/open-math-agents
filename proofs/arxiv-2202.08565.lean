import OMAStatements.S_arxiv_2202_08565

-- Problem: Complete intersections on Veronese surfaces
-- Upstream: formal-conjectures statements/arxiv-2202.08565.lean:0 (declaration OMA.S_arxiv_2202_08565.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

open MvPolynomial OMA.S_arxiv_2202_08565

/-- Any exponent vector of degree at least `d` dominates one of degree exactly `d`. -/
theorem OMA.exists_le_degree {σ : Type*} (d : ℕ) (b : σ →₀ ℕ) (h : d ≤ b.degree) :
    ∃ a : σ →₀ ℕ, a ≤ b ∧ a.degree = d := by
  induction d with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨a, hab, had⟩ := ih (by omega)
    have hne : a ≠ b := by
      rintro rfl
      omega
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hcon
      push Not at hcon
      exact hne (Finsupp.ext hcon)
    have hlt : a i < b i := lt_of_le_of_ne (hab i) hi
    refine ⟨a + Finsupp.single i 1, ?_, ?_⟩
    · intro j
      have hj := hab j
      by_cases hji : j = i
      · subst hji
        simp
        omega
      · simp [Ne.symm hji]
        exact hj
    · rw [map_add, Finsupp.degree_single, had]

/-- Every monomial of degree `t * d` is the image of a monomial of degree `t`. -/
theorem OMA.monomial_lift {K : Type*} [Field K] (n d t : ℕ) :
    ∀ b : Fin (n + 1) →₀ ℕ, b.degree = t * d →
      ∃ m : VeroneseVariables n d →₀ ℕ, m.degree = t ∧
        substitution K n d (monomial m 1) = monomial b 1 := by
  induction t with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]
      simpa using hb
    subst hb0
    refine ⟨0, by simp, ?_⟩
    have h1 : (monomial (0 : VeroneseVariables n d →₀ ℕ) (1 : K)) = 1 := rfl
    have h2 : (monomial (0 : Fin (n + 1) →₀ ℕ) (1 : K)) = 1 := rfl
    rw [h1, h2, map_one]
  | succ t ih =>
    intro b hb
    obtain ⟨a, hab, had⟩ := OMA.exists_le_degree d b (by rw [hb]; nlinarith)
    obtain ⟨c, rfl⟩ : ∃ c, b = c + a := ⟨b - a, (tsub_add_cancel_of_le hab).symm⟩
    have hc : c.degree = t * d := by
      rw [map_add, had] at hb
      nlinarith
    obtain ⟨m, hm, hmc⟩ := ih c hc
    refine ⟨m + Finsupp.single ⟨a, had⟩ 1, ?_, ?_⟩
    · rw [map_add, Finsupp.degree_single, hm]
    · have e1 : (monomial (m + Finsupp.single (⟨a, had⟩ : VeroneseVariables n d) 1) (1 : K))
          = monomial m 1 * X ⟨a, had⟩ := by
        rw [X, monomial_mul, one_mul]
      have e2 : (monomial (c + a) (1 : K)) = monomial c 1 * monomial a 1 := by
        rw [monomial_mul, one_mul]
      rw [e1, e2, map_mul, hmc]
      congr 1
      simp [substitution]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _hn _hd t
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p.IsHomogeneous t := hp
    show (aeval (fun a : VeroneseVariables n d => monomial a.val (1 : K)) p).IsHomogeneous (t * d)
    rw [mul_comm]
    exact hp'.aeval _ (fun a => isHomogeneous_monomial 1 a.2)
  · intro p hp
    have hp' : p.IsHomogeneous (t * d) := hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ ?_
    intro b hb
    have hbd : b.degree = t * d := by
      have hc : coeff b p ≠ 0 := by simpa using hb
      by_contra hne
      exact hc (hp'.coeff_eq_zero hne)
    obtain ⟨m, hm, hmb⟩ := OMA.monomial_lift (K := K) n d t b hbd
    have e : monomial b (coeff b p) = (coeff b p) • monomial b (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e]
    refine Submodule.smul_mem _ _ ?_
    exact ⟨monomial m 1, isHomogeneous_monomial 1 hm, hmb⟩
