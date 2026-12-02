import OMAStatements.S_mo_194343

-- Problem: Prime factors of sum_{i in I} zeta_p^i
-- Upstream: formal-conjectures statements/mo-194343.lean:0 (declaration OMA.S_mo_194343.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open scoped NumberField
open OMA.S_mo_194343

private lemma dvd_norm_of_mem_prime {K : Type} [Field K] [NumberField K]
    {x : 𝓞 K} {l : ℕ} {P : Ideal (𝓞 K)}
    (hunder : P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ)) (hx : x ∈ P) :
    l ∣ (Algebra.norm ℤ x).natAbs := by
  have hmem : (Ideal.absNorm P : 𝓞 K) ∈ P := Ideal.absNorm_mem P
  have hmemZ : (Ideal.absNorm P : ℤ) ∈ P.under ℤ := by
    rw [Ideal.mem_under]
    simpa using hmem
  rw [hunder, Ideal.mem_span_singleton] at hmemZ
  have hl_dvd : l ∣ Ideal.absNorm P := Int.ofNat_dvd.mp hmemZ
  have habs_dvd : Ideal.absNorm P ∣ (Algebra.norm ℤ x).natAbs := by
    have h1 := Ideal.absNorm_dvd_norm_of_mem hx
    exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h1)
  exact hl_dvd.trans habs_dvd

private lemma exists_prime_of_dvd_norm {K : Type} [Field K] [NumberField K]
    {x : 𝓞 K} {l : ℕ} (hl : l.Prime)
    (hdvd : l ∣ (Algebra.norm ℤ x).natAbs) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ x ∈ P := by
  have hdvd_abs : (l : ℤ) ∣ (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) : ℤ) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.ofNat_dvd.mpr hdvd
  obtain ⟨P, hPmax, hunder, hPdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm (Nat.prime_iff_prime_int.mp hl)
      (Ideal.span ({x} : Set (𝓞 K))) hdvd_abs
  exact ⟨P, hPmax.isPrime, hunder, Ideal.le_of_dvd hPdvd (Ideal.mem_span_singleton_self x)⟩

private lemma not_occurs_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {K : Type} [Field K] [NumberField K]
    {z : 𝓞 K} (hz : IsPrimitiveRoot z p) :
    ¬ Occurs (p := p) z p := by
  rintro ⟨I, hI, P, hP, hunder, hmem⟩
  have hne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hI
    simp [rootSum, hemp]
  have hcard_pos : 0 < I.card := hne.card_pos
  have hcard_lt : I.card < p := by
    have hle : I.card ≤ Fintype.card (Fin (p - 1)) := Finset.card_le_univ I
    rw [Fintype.card_fin] at hle
    omega
  have : P.IsPrime := hP
  have : Fact p.Prime := ⟨hp⟩
  let q := Ideal.Quotient.mk P
  have : CharP (𝓞 K ⧸ P) p := by
    refine ⟨fun n => ?_⟩
    change q (n : 𝓞 K) = 0 ↔ p ∣ n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h1 : (n : 𝓞 K) ∈ P ↔ (n : ℤ) ∈ P.under ℤ := by
      rw [Ideal.mem_under]
      simp
    rw [h1, hunder, Ideal.mem_span_singleton, Int.ofNat_dvd]
  have hqz : q z = 1 := by
    have hpow : (q z - 1) ^ p = 0 := by
      change frobenius (𝓞 K ⧸ P) p (q z - 1) = 0
      rw [map_sub, map_one, frobenius_def, ← map_pow, hz.pow_eq_one, map_one, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
  have hsum : q (rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
    unfold rootSum
    rw [map_sum]
    simp [hqz]
  have hzero : (I.card : 𝓞 K ⧸ P) = 0 := by
    rw [← hsum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hdvd : p ∣ I.card := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p I.card).mp hzero
  have hle : p ≤ I.card := Nat.le_of_dvd hcard_pos hdvd
  omega

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp hp3 K _ _ _ z hz
  refine ⟨fun l hl => ?_, not_occurs_p hp hp3 hz⟩
  constructor
  · rintro ⟨I, hI, P, hP, hunder, hmem⟩
    classical
    have hdvd : l ∣ (Algebra.norm ℤ (rootSum z I)).natAbs :=
      dvd_norm_of_mem_prime hunder hmem
    unfold normProduct
    have hmemI : I ∈ Finset.univ.filter (fun I : Finset (Fin (p - 1)) => rootSum z I ≠ 0) := by
      simp [hI]
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hmemI)
  · intro hdvd
    unfold normProduct at hdvd
    rw [hl.prime.dvd_finsetProd_iff] at hdvd
    obtain ⟨I, hI_mem, hI_dvd⟩ := hdvd
    have hI : rootSum z I ≠ 0 := by
      simpa using hI_mem
    obtain ⟨P, hP, hunder, hmem⟩ := exists_prime_of_dvd_norm hl hI_dvd
    exact ⟨I, hI, P, hP, hunder, hmem⟩
