import OMAStatements.S_arxiv_2604_15189

-- Problem: Counting Theorems for Algebraic Relations
-- Upstream: formal-conjectures statements/arxiv-2604.15189.lean:0 (declaration OMA.S_arxiv_2604_15189.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main := by
  intro n Q δ τ hQ hδ hτ hdeg hcoeff
  have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  have hnorm_pos : 0 < OMA.S_arxiv_2604_15189.projectiveNormSq Q := by
    unfold OMA.S_arxiv_2604_15189.projectiveNormSq
    obtain ⟨m₀, hm₀⟩ := hsupp_ne
    refine Finset.sum_pos' ?_ ⟨m₀, hm₀, ?_⟩
    · intro m _
      positivity
    · have hc : ((Q.coeff m₀ : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast MvPolynomial.mem_support_iff.mp hm₀
      have hmult : (0 : ℝ) < Nat.multinomial Finset.univ
          (Fin.cons (Q.totalDegree - m₀.sum fun x k => k) fun i => m₀ i) := by
        exact_mod_cast Nat.multinomial_pos Finset.univ _
      exact div_pos (sq_pos_of_ne_zero hc) hmult
  have hdeg_elem : ∀ m ∈ Q.support, ∀ i : Fin n, m i ≤ Q.totalDegree := by
    intro m hm i
    have hsum : (m.sum fun _ k => k) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm
    by_cases hi : i ∈ m.support
    · have hle : m i ≤ ∑ j ∈ m.support, m j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      exact le_trans hle hsum
    · have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
      omega
  have hcard : Q.support.card ≤ (Q.totalDegree + 1) ^ n := by
    let f : (Fin n →₀ ℕ) → (Fin n → Fin (Q.totalDegree + 1)) :=
      fun m i => ⟨min (m i) Q.totalDegree, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hle := Finset.card_le_card_of_injOn f
      (s := Q.support) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
      (fun m₁ hm₁ m₂ hm₂ hEq => by
        ext i
        have h1 : m₁ i ≤ Q.totalDegree := hdeg_elem m₁ hm₁ i
        have h2 : m₂ i ≤ Q.totalDegree := hdeg_elem m₂ hm₂ i
        have hi := congrArg (fun g => (g i).1) hEq
        dsimp [f] at hi
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hi
        exact hi)
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  have hnorm_le : OMA.S_arxiv_2604_15189.projectiveNormSq Q ≤ (Real.exp τ * δ ^ n) ^ 2 := by
    unfold OMA.S_arxiv_2604_15189.projectiveNormSq
    have hterm : ∀ m ∈ Q.support,
        (((Q.coeff m : ℤ) : ℝ) ^ 2) /
          (Nat.multinomial Finset.univ
            (Fin.cons (Q.totalDegree - m.sum fun x k => k) fun i => m i) : ℝ) ≤
          (Real.exp τ) ^ 2 := by
      intro m hm
      have hmult_ge : (1 : ℝ) ≤ Nat.multinomial Finset.univ
          (Fin.cons (Q.totalDegree - m.sum fun x k => k) fun i => m i) := by
        exact_mod_cast Nat.multinomial_pos Finset.univ _
      have hdiv : (((Q.coeff m : ℤ) : ℝ) ^ 2) /
          (Nat.multinomial Finset.univ
            (Fin.cons (Q.totalDegree - m.sum fun x k => k) fun i => m i) : ℝ) ≤
          ((Q.coeff m : ℤ) : ℝ) ^ 2 :=
        div_le_self (sq_nonneg _) hmult_ge
      have habs := hcoeff m hm
      have hsq : ((Q.coeff m : ℤ) : ℝ) ^ 2 ≤ (Real.exp τ) ^ 2 := by
        rw [← sq_abs ((Q.coeff m : ℤ) : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact le_trans hdiv hsq
    have hsum_le : ∑ m ∈ Q.support,
        (((Q.coeff m : ℤ) : ℝ) ^ 2) /
          (Nat.multinomial Finset.univ
            (Fin.cons (Q.totalDegree - m.sum fun x k => k) fun i => m i) : ℝ) ≤
        (Q.support.card : ℝ) * (Real.exp τ) ^ 2 := by
      calc
        _ ≤ ∑ _m ∈ Q.support, (Real.exp τ) ^ 2 := Finset.sum_le_sum hterm
        _ = (Q.support.card : ℝ) * (Real.exp τ) ^ 2 := by simp [nsmul_eq_mul]
    have hcard_r : (Q.support.card : ℝ) ≤ (δ ^ n) ^ 2 := by
      have h1 : (Q.support.card : ℝ) ≤ ((Q.totalDegree : ℝ) + 1) ^ n := by
        exact_mod_cast hcard
      have hbase : (Q.totalDegree : ℝ) + 1 ≤ δ ^ 2 := by nlinarith [hδ, hdeg]
      have h2 : ((Q.totalDegree : ℝ) + 1) ^ n ≤ (δ ^ 2) ^ n :=
        pow_le_pow_left₀ (by positivity) hbase n
      have h3 : (δ ^ 2) ^ n = (δ ^ n) ^ 2 := by ring
      linarith
    calc
      _ ≤ (Q.support.card : ℝ) * (Real.exp τ) ^ 2 := hsum_le
      _ ≤ (δ ^ n) ^ 2 * (Real.exp τ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hcard_r (sq_nonneg _)
      _ = (Real.exp τ * δ ^ n) ^ 2 := by ring
  have hsqrt_pos : 0 < Real.sqrt (OMA.S_arxiv_2604_15189.projectiveNormSq Q) :=
    Real.sqrt_pos.mpr hnorm_pos
  have hsqrt_le : Real.sqrt (OMA.S_arxiv_2604_15189.projectiveNormSq Q) ≤ Real.exp τ * δ ^ n := by
    have hδn : 0 ≤ Real.exp τ * δ ^ n := by positivity
    calc
      Real.sqrt (OMA.S_arxiv_2604_15189.projectiveNormSq Q)
          ≤ Real.sqrt ((Real.exp τ * δ ^ n) ^ 2) := Real.sqrt_le_sqrt hnorm_le
      _ = Real.exp τ * δ ^ n := Real.sqrt_sq hδn
  have hδ_ne : δ ^ n ≠ 0 := pow_ne_zero n (by linarith)
  have hexp_ne : Real.exp τ ≠ 0 := Real.exp_ne_zero τ
  calc
    Real.log (Real.sqrt (OMA.S_arxiv_2604_15189.projectiveNormSq Q))
        ≤ Real.log (Real.exp τ * δ ^ n) := Real.log_le_log hsqrt_pos hsqrt_le
    _ = Real.log (Real.exp τ) + Real.log (δ ^ n) := Real.log_mul hexp_ne hδ_ne
    _ = τ + (n : ℝ) * Real.log δ := by rw [Real.log_exp, Real.log_pow]
