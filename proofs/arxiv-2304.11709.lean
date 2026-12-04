import OMAStatements.S_arxiv_2304_11709

open Polynomial OMA.S_arxiv_2304_11709

private theorem derivativeFactor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((n + (p - 1)).descFactorial (p - 1) : ZMod p) =
      if p ∣ n then -1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  by_cases hn : p ∣ n
  · rw [if_pos hn, ← ZMod.wilsons_lemma p, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    have hcast : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hn
    apply Finset.prod_congr rfl
    intro i _
    simp [Nat.cast_add, hcast, add_comm]
  · rw [if_neg hn]
    have hr : n % p < p := Nat.mod_lt n hp.pos
    have hr0 : n % p ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
    let i := p - n % p - 1
    have hi : i ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by dsimp [i]; omega)
    apply Finset.prod_eq_zero hi
    apply (ZMod.natCast_eq_zero_iff _ _).2
    refine ⟨n / p + 1, ?_⟩
    have hdiv := Nat.mod_add_div n p
    rw [Nat.mul_succ]
    dsimp [i]
    omega

private theorem expand_eq_prime_pow (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    expand (ZMod p) p f = f ^ p := by
  have h : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext a
    change a ^ p = a
    simpa only [ZMod.card] using FiniteField.pow_card a
  simpa only [h, Polynomial.map_id] using Polynomial.map_frobenius_expand p f

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p _ f
  have hp : p.Prime := Fact.out
  rw [← expand_eq_prime_pow]
  ext n
  rw [coeff_expand hp.pos, coeff_neg, coeff_iterate_derivative, nsmul_eq_mul,
    derivativeFactor]
  by_cases hn : p ∣ n
  · have hmul : (n / p + 1) * p = n + (p - 1) + 1 := by
      rw [Nat.add_mul, one_mul, Nat.div_mul_cancel hn]
      rw [Nat.add_assoc, Nat.sub_add_cancel hp.one_lt.le]
    rw [if_pos hn, if_pos hn, cartier, coeff_divX, coeff_contract hp.ne_zero, hmul,
      coeff_X_mul, neg_one_mul, neg_neg]
  · rw [if_neg hn, if_neg hn, zero_mul, neg_zero]
