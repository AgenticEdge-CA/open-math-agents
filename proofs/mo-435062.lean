import OMAStatements.S_mo_435062

-- Problem: Bounding number of solutions of a congruence
-- Upstream: formal-conjectures statements/mo-435062.lean:0 (declaration OMA.S_mo_435062.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

namespace MO435062
open OMA.S_mo_435062 ArithmeticFunction

theorem succ_pow_le (k a : ℕ) (hk : 1 ≤ k) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  have h1 : a + 1 ≤ k * (a / k + 1) := by
    have := Nat.div_add_mod a k
    have h2 := Nat.mod_lt a (show k > 0 by omega)
    nlinarith
  have h2 : a / k + 1 ≤ 2 ^ (a / k) := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * 2 ^ (a / k)) ^ k :=
        Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left k h2)) k
    _ = k ^ k * 2 ^ (a / k * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k ^ k * 2 ^ a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self a k))

theorem tau_aux (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    n.divisors.card ^ k ≤ k ^ (k * (n.primeFactors.filter (· < 2 ^ k)).card) * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp; omega
  | one => simp
  | prime_pow p a hp ha =>
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
      Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hp2 : p < 2 ^ k
    · rw [Finset.filter_singleton, if_pos hp2, Finset.card_singleton, mul_one]
      exact (succ_pow_le k a hk).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le a))
    · rw [Finset.filter_singleton, if_neg hp2]
      simp only [Finset.card_empty, mul_zero, pow_zero, one_mul]
      calc (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ a := Nat.pow_le_pow_left (by omega) a
  | coprime a b ha hb hab iha ihb =>
    rw [hab.card_divisors_mul, hab.primeFactors_mul, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hab.disjoint_primeFactors), mul_pow, mul_add, pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ (k ^ (k * (a.primeFactors.filter (· < 2 ^ k)).card) * a) *
          (k ^ (k * (b.primeFactors.filter (· < 2 ^ k)).card) * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

theorem tau_pow_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n := by
  refine (tau_aux k hk n).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk
    (Nat.mul_le_mul_left _ ?_)))
  calc (n.primeFactors.filter (· < 2 ^ k)).card ≤ (Finset.range (2 ^ k)).card :=
        Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter] at hx
          exact Finset.mem_range.2 hx.2)
    _ = 2 ^ k := Finset.card_range _

theorem tuple_count (D : Finset ℕ) (K : ℕ) : ∃ T : Finset ℕ, T.card ≤ (D.card + 1) ^ K ∧
    ∀ l : List ℕ, l.length ≤ K → (∀ x ∈ l, x ∈ D) → l.prod ∈ T := by
  induction K with
  | zero =>
    refine ⟨{1}, by simp, fun l hl _ => ?_⟩
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ K ih =>
    obtain ⟨T, hT, hl⟩ := ih
    refine ⟨Finset.image₂ (· * ·) (insert 1 D) T, ?_, fun l hlen hmem => ?_⟩
    · calc _ ≤ (insert 1 D).card * T.card := Finset.card_image₂_le _ _ _
        _ ≤ (D.card + 1) * (D.card + 1) ^ K :=
          Nat.mul_le_mul (Finset.card_insert_le _ _) hT
        _ = _ := by ring
    · cases l with
      | nil =>
        exact Finset.mem_image₂.2 ⟨1, Finset.mem_insert_self _ _, 1,
          by simpa using hl [] (by simp) (by simp), by simp⟩
      | cons x t =>
        refine Finset.mem_image₂.2 ⟨x, Finset.mem_insert_of_mem (hmem x (by simp)), t.prod,
          hl t (by simpa using hlen) (fun y hy => hmem y (by simp [hy])), by simp⟩


theorem carm_ne_zero (d : ℕ) (hd : d ≠ 0) : carmichael d ≠ 0 := by
  intro h
  have h1 := carmichael_dvd_totient d
  rw [h] at h1
  have := Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)
  have := Nat.eq_zero_of_zero_dvd h1
  omega

theorem pred_dvd_carm (d p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : (p - 1) ∣ carmichael d := by
  by_cases hp2 : p = 2
  · subst hp2; simp
  · have h := carmichael_pow_of_prime_ne_two 1 hp hp2
    rw [pow_one, Nat.totient_prime hp] at h
    rw [← h]
    exact carmichael_dvd hpd

theorem ker_bound (d i : ℕ) (hd : d ≠ 0) (hi : i ∣ carmichael d) :
    solutionCount d i * (carmichael d / i) ≤ d.totient := by
  have : NeZero d := ⟨hd⟩
  have hl0 := carm_ne_zero d hd
  have hi0 : i ≠ 0 := fun h => hl0 (Nat.eq_zero_of_zero_dvd (h ▸ hi))
  let f : (ZMod d)ˣ →* (ZMod d)ˣ := powMonoidHom i
  have hb : Nat.card f.ker * Nat.card f.range = d.totient := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  have hc : carmichael d / i ≤ Nat.card f.range := by
    obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
      (Monoid.exponent_ne_zero.1 (by rw [← carmichael_eq_exponent hd]; exact hl0) :
        Monoid.ExponentExists (ZMod d)ˣ)
    rw [← carmichael_eq_exponent hd] at hg
    have h1 : orderOf (g ^ i) = carmichael d / i := by
      rw [orderOf_pow_of_dvd hi0 (hg ▸ hi), hg]
    have hmem : g ^ i ∈ f.range := ⟨g, rfl⟩
    have h2 : orderOf (⟨g ^ i, hmem⟩ : f.range) = carmichael d / i := by
      rw [← Subgroup.orderOf_coe]; exact h1
    rw [← h2]
    exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)
  have ha : solutionCount d i ≤ Nat.card f.ker := by
    unfold solutionCount
    rw [← Nat.card_eq_finsetCard]
    have hcop : ∀ x : ℕ, x ^ i ≡ 1 [MOD d] → x.Coprime d := by
      intro x hx
      refine Nat.coprime_of_mul_modEq_one (x ^ (i - 1)) ?_
      rwa [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
    refine Nat.card_le_card_of_injective
      (fun x : {x // x ∈ (Finset.Icc 1 d).filter (fun x => x ^ i ≡ 1 [MOD d])} =>
        (⟨ZMod.unitOfCoprime x.1 (hcop x.1 (Finset.mem_filter.1 x.2).2), by
          rw [MonoidHom.mem_ker]
          apply Units.ext
          have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Finset.mem_filter.1 x.2).2
          simpa [f] using this⟩ : f.ker)) ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have h1 : ((x : ℕ) : ZMod d) = (y : ZMod d) := by
      have := congrArg (fun u : f.ker => ((u : (ZMod d)ˣ) : ZMod d)) hxy
      simpa using this
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
    have hx1 := Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1
    have hy1 := Finset.mem_Icc.1 (Finset.mem_filter.1 hy).1
    apply Subtype.ext
    show x = y
    rcases Nat.le_total x y with h | h
    · have := (Nat.modEq_iff_dvd' h).1 h2
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    · have := (Nat.modEq_iff_dvd' h).1 h2.symm
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
  calc solutionCount d i * (carmichael d / i) ≤ Nat.card f.ker * Nat.card f.range :=
        Nat.mul_le_mul ha hc
    _ = d.totient := hb

theorem weighted_le (d : ℕ) (hd : d ≠ 0) :
    weightedCount d ≤ ((carmichael d).divisors.card : ℝ) * d / carmichael d := by
  have hl0 := carm_ne_zero d hd
  have hlpos : (0 : ℝ) < carmichael d := by exact_mod_cast Nat.pos_of_ne_zero hl0
  unfold weightedCount
  have : ∀ i ∈ (carmichael d).divisors,
      (solutionCount d i : ℝ) / i ≤ (d : ℝ) / carmichael d := by
    intro i hi
    have hid := Nat.dvd_of_mem_divisors hi
    have hi0 : 0 < i := Nat.pos_of_mem_divisors hi
    have hk := ker_bound d i hd hid
    have h3 : solutionCount d i * carmichael d ≤ d * i := by
      calc solutionCount d i * carmichael d
          = solutionCount d i * (carmichael d / i) * i := by
            rw [mul_assoc, Nat.div_mul_cancel hid]
        _ ≤ d.totient * i := Nat.mul_le_mul_right _ hk
        _ ≤ d * i := Nat.mul_le_mul_right _ (Nat.totient_le d)
    rw [div_le_div_iff₀ (by exact_mod_cast hi0) hlpos]
    exact_mod_cast h3
  calc _ ≤ ∑ _i ∈ (carmichael d).divisors, (d : ℝ) / carmichael d := Finset.sum_le_sum this
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring


def smoothPart (Y d : ℕ) : ℕ := ∏ p ∈ d.primeFactors.filter (· ≤ Y), p ^ d.factorization p

def roughPart (Y d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ≤ Y), p ^ d.factorization p

theorem smooth_mul_rough (Y d : ℕ) (hd : d ≠ 0) : smoothPart Y d * roughPart Y d = d := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hd

theorem rough_list (N Y K d : ℕ) (hd : d ≠ 0) (hdN : d ≤ N) (hY : N < (Y + 1) ^ K) :
    ∃ l : List ℕ, l.length ≤ K ∧
      (∀ x ∈ l, x ∈ (carmichael d).divisors.image (· + 1)) ∧ l.prod = roughPart Y d := by
  have hsr := smooth_mul_rough Y d hd
  have hr0 : roughPart Y d ≠ 0 := fun h => hd (by rw [← hsr, h, mul_zero])
  have hrd : roughPart Y d ∣ d := Dvd.intro_left _ hsr
  have key : ∀ p ∈ (roughPart Y d).primeFactorsList, p.Prime ∧ p ∣ d ∧ ¬ p ≤ Y := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hpr := Nat.dvd_of_mem_primeFactorsList hp
    refine ⟨hpp, hpr.trans hrd, ?_⟩
    unfold roughPart at hpr
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hpr
    have hq' := Finset.mem_filter.1 hq
    have hqp := Nat.prime_of_mem_primeFactors hq'.1
    have := (Nat.prime_dvd_prime_iff_eq hpp hqp).1 (hpp.dvd_of_dvd_pow hpq)
    rw [this]; exact hq'.2
  refine ⟨(roughPart Y d).primeFactorsList, ?_, ?_, Nat.prod_primeFactorsList hr0⟩
  · by_contra hlen
    have h1 : (Y + 1) ^ K ≤ (Y + 1) ^ (roughPart Y d).primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (Y + 1) ^ (roughPart Y d).primeFactorsList.length ≤
        (roughPart Y d).primeFactorsList.prod :=
      List.pow_card_le_prod _ _ (fun x hx => by have := (key x hx).2.2; omega)
    rw [Nat.prod_primeFactorsList hr0] at h2
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hrd
    omega
  · intro p hp
    obtain ⟨hpp, hpd, _⟩ := key p hp
    refine Finset.mem_image.2 ⟨p - 1, ?_, ?_⟩
    · exact Nat.mem_divisors.2 ⟨pred_dvd_carm d p hpp hpd, carm_ne_zero d hd⟩
    · have := hpp.two_le; omega

theorem enc_count (N Y K T S M : ℕ) (hY : N < (Y + 1) ^ K)
    (hM : ∀ L < T, (L.divisors.card + 1) ^ K ≤ M) :
    ((Finset.Icc 1 N).filter (fun d => carmichael d < T ∧ smoothPart Y d ≤ S)).card
      ≤ T * S * M := by
  classical
  set A := (Finset.Icc 1 N).filter (fun d => carmichael d < T ∧ smoothPart Y d ≤ S) with hA
  have hfib : ∀ L ∈ Finset.range T, (A.filter (fun d => carmichael d = L)).card ≤ S * M := by
    intro L hL
    obtain ⟨TT, hTT, hl⟩ := tuple_count (L.divisors.image (· + 1)) K
    have hinj : (A.filter (fun d => carmichael d = L)).card ≤ (Finset.Icc 1 S ×ˢ TT).card := by
      refine Finset.card_le_card_of_injOn (fun d => (smoothPart Y d, roughPart Y d)) ?_ ?_
      · intro d hd
        have hd := Finset.mem_coe.1 hd
        obtain ⟨hdA, hdL⟩ := Finset.mem_filter.1 hd
        obtain ⟨hdI, _, hdS⟩ := Finset.mem_filter.1 hdA
        have hd1 := Finset.mem_Icc.1 hdI
        have hd0 : d ≠ 0 := by omega
        have hsr := smooth_mul_rough Y d hd0
        have hs0 : smoothPart Y d ≠ 0 := fun h => hd0 (by rw [← hsr, h, zero_mul])
        obtain ⟨l, hlen, hmem, hprod⟩ := rough_list N Y K d hd0 hd1.2 hY
        rw [hdL] at hmem
        refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero hs0, hdS⟩, ?_⟩)
        show roughPart Y d ∈ TT
        rw [← hprod]; exact hl l hlen hmem
      · intro d hd e he hde
        have hd := Finset.mem_coe.1 hd
        have he := Finset.mem_coe.1 he
        have hd1 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1
        have he1 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
        have h1 := (Prod.mk.injEq _ _ _ _).mp hde
        rw [← smooth_mul_rough Y d (by omega), ← smooth_mul_rough Y e (by omega), h1.1, h1.2]
    calc _ ≤ (Finset.Icc 1 S ×ˢ TT).card := hinj
      _ = S * TT.card := by rw [Finset.card_product, Nat.card_Icc]; simp
      _ ≤ S * M := Nat.mul_le_mul_left _ (hTT.trans ((Nat.pow_le_pow_left
          (Nat.succ_le_succ Finset.card_image_le) K).trans (hM L (Finset.mem_range.1 hL))))
  have hmaps : ∀ d ∈ A, carmichael d ∈ Finset.range T := fun d hd =>
    Finset.mem_range.2 (Finset.mem_filter.1 hd).2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc _ ≤ ∑ _L ∈ Finset.range T, S * M := Finset.sum_le_sum hfib
    _ = T * S * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

theorem mertens (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log Y + Real.log 4 := by
  set P := (Finset.range (Y + 1)).filter Nat.Prime with hP
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hPmem : ∀ p ∈ P, p.Prime ∧ p ≤ Y := fun p hp => by
    have := Finset.mem_filter.1 hp
    exact ⟨this.2, by have := Finset.mem_range.1 this.1; omega⟩
  have hfac : ∏ p ∈ (Nat.factorial Y).primeFactors, p ^ (Nat.factorial Y).factorization p
      = Nat.factorial Y := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero Y)
  have hfacR : ∏ p ∈ (Nat.factorial Y).primeFactors,
      ((p : ℝ)) ^ (Nat.factorial Y).factorization p = (Nat.factorial Y : ℝ) := by
    exact_mod_cast hfac
  have h1 : Real.log (Nat.factorial Y : ℝ) = ∑ p ∈ (Nat.factorial Y).primeFactors,
      ((Nat.factorial Y).factorization p : ℝ) * Real.log p := by
    rw [← hfacR, Real.log_prod]
    · exact Finset.sum_congr rfl (fun p _ => Real.log_pow _ _)
    · intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have hsub : P ⊆ (Nat.factorial Y).primeFactors := fun p hp => by
    obtain ⟨hpp, hpY⟩ := hPmem p hp
    exact Nat.mem_primeFactors.2 ⟨hpp, hpp.dvd_factorial.2 hpY, Nat.factorial_ne_zero Y⟩
  have h2 : ∑ p ∈ P, ((Y : ℝ) / p - 1) * Real.log p ≤ Real.log (Nat.factorial Y : ℝ) := by
    rw [h1]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · intro p hp
      obtain ⟨hpp, hpY⟩ := hPmem p hp
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      refine mul_le_mul_of_nonneg_right ?_ hlog
      have hv : Y / p ≤ (Nat.factorial Y).factorization p := by
        rw [Nat.factorization_factorial hpp (Nat.lt_succ_self _)]
        have h1m : 1 ∈ Finset.Ico 1 (Nat.log p Y).succ :=
          Finset.mem_Ico.2 ⟨le_refl _, Nat.succ_lt_succ (Nat.log_pos hpp.one_lt hpY)⟩
        have := Finset.single_le_sum (f := fun i => Y / p ^ i) (fun i _ => Nat.zero_le _) h1m
        simpa using this
      have hlt : Y < p * (Y / p + 1) := Nat.lt_mul_div_succ Y hpp.pos
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlt' : (Y : ℝ) < p * ((Y / p : ℕ) + 1) := by exact_mod_cast hlt
      have hv' : ((Y / p : ℕ) : ℝ) ≤ (Nat.factorial Y).factorization p := by exact_mod_cast hv
      have : (Y : ℝ) / p < ((Y / p : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hpR]; linarith
      linarith
    · intro p _ _
      have : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      positivity
  have h3 : Real.log (Nat.factorial Y : ℝ) ≤ Y * Real.log Y := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast Nat.factorial_pos Y) ?_
    exact_mod_cast Nat.factorial_le_pow Y
  have h4 : ∑ p ∈ P, Real.log p ≤ Y * Real.log 4 := by
    have hprim : (∏ p ∈ P, (p : ℝ)) = (primorial Y : ℝ) := by
      unfold primorial; push_cast; rfl
    rw [← Real.log_prod, hprim]
    · have h5 : (primorial Y : ℝ) ≤ (4 : ℝ) ^ Y := by exact_mod_cast primorial_le_four_pow Y
      have := Real.log_le_log (by exact_mod_cast primorial_pos Y) h5
      rwa [Real.log_pow] at this
    · intro p hp
      have := (hPmem p hp).1.pos
      positivity
  have h6 : ∑ p ∈ P, ((Y : ℝ) / p - 1) * Real.log p
      = Y * (∑ p ∈ P, Real.log p / p) - ∑ p ∈ P, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have h7 : (Y : ℝ) * (∑ p ∈ P, Real.log p / p) ≤ Y * (Real.log Y + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left h7 hYpos

theorem sum_fact (N p : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, d.factorization p = (Nat.factorial N).factorization p := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n)]
    simp [add_comm]

theorem fact_val_le (N p : ℕ) (hp : p.Prime) :
    ((Nat.factorial N).factorization p : ℝ) ≤ 2 * N / p := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial (p := p) N
  rw [← Nat.factorization_def _ hp] at h
  have h1 : (p - 1) * (Nat.factorial N).factorization p ≤ N := by rw [h]; exact Nat.sub_le _ _
  have h2 : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  have h3 : p * (Nat.factorial N).factorization p ≤ 2 * N := by nlinarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [le_div_iff₀ hpR]
  have : ((p * (Nat.factorial N).factorization p : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast h3
  push_cast at this
  linarith

theorem exc_count (N Y : ℕ) (hY : 1 ≤ Y) :
    (((Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8)).card : ℝ) * Real.log N
      ≤ 16 * N * (Real.log Y + Real.log 4) := by
  set P := (Finset.range (Y + 1)).filter Nat.Prime with hP
  have hs1 : ∀ d ∈ Finset.Icc 1 N, 1 ≤ smoothPart Y d := by
    intro d hd
    have hd0 : d ≠ 0 := by have := Finset.mem_Icc.1 hd; omega
    have hsr := smooth_mul_rough Y d hd0
    exact Nat.pos_of_ne_zero (fun h => hd0 (by rw [← hsr, h, zero_mul]))
  have hb : ∀ d ∈ Finset.Icc 1 N, Real.log (smoothPart Y d)
      ≤ ∑ p ∈ P, (d.factorization p : ℝ) * Real.log p := by
    intro d hd
    have hcast : ((smoothPart Y d : ℕ) : ℝ)
        = ∏ p ∈ d.primeFactors.filter (· ≤ Y), ((p : ℝ)) ^ d.factorization p := by
      unfold smoothPart; push_cast; rfl
    rw [hcast, Real.log_prod]
    · have hsub : d.primeFactors.filter (· ≤ Y) ⊆ P := fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          Nat.prime_of_mem_primeFactors h1⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun p _ => Real.log_pow _ _)))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      intro p _ _
      have : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      positivity
    · intro p hp
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
      positivity
  have hsum : ∑ d ∈ Finset.Icc 1 N, Real.log (smoothPart Y d)
      ≤ 2 * N * (Real.log Y + Real.log 4) := by
    calc ∑ d ∈ Finset.Icc 1 N, Real.log (smoothPart Y d)
        ≤ ∑ d ∈ Finset.Icc 1 N, ∑ p ∈ P, (d.factorization p : ℝ) * Real.log p :=
          Finset.sum_le_sum hb
      _ = ∑ p ∈ P, ((Nat.factorial N).factorization p : ℝ) * Real.log p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [← Finset.sum_mul, ← sum_fact N p, Nat.cast_sum]
      _ ≤ ∑ p ∈ P, 2 * N * (Real.log p / p) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpp := (Finset.mem_filter.1 hp).2
          have h1 := fact_val_le N p hpp
          have h2 : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          calc _ ≤ 2 * N / p * Real.log p := mul_le_mul_of_nonneg_right h1 h2
            _ = _ := by ring
      _ = 2 * N * ∑ p ∈ P, Real.log p / p := by rw [Finset.mul_sum]
      _ ≤ 2 * N * (Real.log Y + Real.log 4) :=
          mul_le_mul_of_nonneg_left (mertens Y hY) (by positivity)
  have ha : (((Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8)).card : ℝ) * Real.log N
      ≤ ∑ d ∈ Finset.Icc 1 N, 8 * Real.log (smoothPart Y d) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum (g := fun d => 8 * Real.log (smoothPart Y d)) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    · intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
      have hN0 : 0 < N := by have := Finset.mem_Icc.1 hd1; omega
      have h1 : (N : ℝ) ≤ (smoothPart Y d : ℝ) ^ 8 := by exact_mod_cast hd2.le
      have := Real.log_le_log (by exact_mod_cast hN0) h1
      rw [Real.log_pow] at this
      exact_mod_cast this
    · intro d hd _
      have : (0 : ℝ) ≤ Real.log (smoothPart Y d) := Real.log_natCast_nonneg _
      positivity
  rw [← Finset.mul_sum] at ha
  linarith

theorem root_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : n ≠ 0) :
    (a ^ (1 / (n : ℝ))) ^ n = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_one]

theorem good_of (d : ℕ) (hd : d ≠ 0) (h : d ^ 2 ≤ (carmichael d) ^ 3) :
    weightedCount d ≤ (4 : ℝ) ^ 64 * (carmichael d : ℝ) ^ (3 / 4 : ℝ) := by
  have hl0 := carm_ne_zero d hd
  have hlpos : (0 : ℝ) < carmichael d := by exact_mod_cast Nat.pos_of_ne_zero hl0
  set y : ℝ := (carmichael d : ℝ) ^ (1 / ((4 : ℕ) : ℝ)) with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos hlpos _
  have hy4 : y ^ 4 = carmichael d := root_pow _ hlpos.le 4 (by norm_num)
  have hy3 : (carmichael d : ℝ) ^ (3 / 4 : ℝ) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]
    norm_num
  set B : ℝ := (4 : ℝ) ^ 64 with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have htau := tau_pow_le 4 (by norm_num) (carmichael d)
  have htauR : ((carmichael d).divisors.card : ℝ) ^ 4 ≤ B * y ^ 4 := by
    rw [hy4, hB]
    have : (((carmichael d).divisors.card ^ 4 : ℕ) : ℝ)
        ≤ ((4 ^ (4 * 2 ^ 4) * carmichael d : ℕ) : ℝ) := by exact_mod_cast htau
    push_cast at this
    norm_num at this ⊢
    exact this
  have htau1 : ((carmichael d).divisors.card : ℝ) ≤ B * y := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [mul_pow]
    have : B ≤ B ^ 4 := le_self_pow₀ hB1 (by norm_num)
    nlinarith [pow_pos hypos 4]
  have hd6 : (d : ℝ) ≤ y ^ 6 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have : ((d ^ 2 : ℕ) : ℝ) ≤ (((carmichael d) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [← hy4] at this
    calc (d : ℝ) ^ 2 ≤ (y ^ 4) ^ 3 := this
      _ = (y ^ 6) ^ 2 := by ring
  refine (weighted_le d hd).trans ?_
  rw [hy3, ← hy4, div_le_iff₀ (by positivity)]
  have h1 : ((carmichael d).divisors.card : ℝ) * d ≤ B * y * y ^ 6 :=
    mul_le_mul htau1 hd6 (Nat.cast_nonneg _) (by positivity)
  calc _ ≤ B * y * y ^ 6 := h1
    _ = B * y ^ 3 * y ^ 4 := by ring

theorem root_exists (N K : ℕ) (hK : 1 ≤ K) : ∃ Y, Y ^ K ≤ N ∧ N < (Y + 1) ^ K := by
  have hex : ∃ y, N < (y + 1) ^ K :=
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N)
      (by simpa using Nat.pow_le_pow_right (Nat.succ_pos N) hK)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0, zero_pow (by omega)]; exact Nat.zero_le _
  · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega

theorem bad_bound (η : ℝ) (hη : 0 < η) : ∃ N0 : ℕ, ∀ N ≥ N0,
    (((Finset.Icc 1 N).filter (fun d => (carmichael d) ^ 3 < d ^ 2)).card : ℝ) ≤ η * N := by
  set K : ℕ := ⌈64 / η⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hKη : 64 / η ≤ (K : ℝ) := by
    have := Nat.le_ceil (64 / η)
    rw [hKdef]; push_cast; linarith
  set k : ℕ := K * 16 with hk
  have hk1 : 1 ≤ k := by omega
  set B : ℕ := k ^ (k * 2 ^ k) with hBdef
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  set D : ℝ := (2 : ℝ) ^ k * B * 4 with hDdef
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [hDdef]; nlinarith
  refine ⟨⌈(4 * D / η) ^ 48⌉₊ + ⌈Real.exp (64 * Real.log 4 / η)⌉₊ + 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNa : (4 * D / η) ^ 48 ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil ((4 * D / η) ^ 48)
    have h2 : ((⌈(4 * D / η) ^ 48⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega)
    linarith
  have hNb : Real.exp (64 * Real.log 4 / η) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (64 * Real.log 4 / η))
    have h2 : ((⌈Real.exp (64 * Real.log 4 / η)⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega)
    linarith
  have hlogN : 64 * Real.log 4 / η ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) hNb
    rwa [Real.log_exp] at this
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogNpos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlogN
  -- the 48th root
  set x : ℝ := (N : ℝ) ^ (1 / ((48 : ℕ) : ℝ)) with hx
  have hx48 : x ^ 48 = N := root_pow _ hNpos.le 48 (by norm_num)
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1R (by positivity)
  have hxpos : 0 < x := by linarith
  have hxD : 4 * D / η ≤ x := by
    refine le_of_pow_le_pow_left₀ (n := 48) (by norm_num) hxpos.le ?_
    rw [hx48]; exact hNa
  obtain ⟨Y, hY1, hY2⟩ := root_exists N K hK1
  have hYpos : 1 ≤ Y := by
    by_contra h0
    have : Y = 0 := by omega
    rw [this] at hY2
    simp at hY2
    omega
  have hlogY : (K : ℝ) * Real.log Y ≤ Real.log N := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast Nat.pow_pos (n := K) (by omega : 0 < Y)) ?_
    exact_mod_cast hY1
  set T : ℕ := ⌈x ^ 32⌉₊ with hT
  set S : ℕ := ⌊x ^ 6⌋₊ with hS
  set M : ℕ := ⌊D * x ^ 3⌋₊ with hM
  have hTR : (T : ℝ) ≤ 2 * x ^ 32 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ x ^ 32)).le
    have h2 : (1 : ℝ) ≤ x ^ 32 := one_le_pow₀ hx1
    linarith
  have hSR : (S : ℝ) ≤ x ^ 6 := Nat.floor_le (by positivity)
  have hMR : (M : ℝ) ≤ D * x ^ 3 := Nat.floor_le (by positivity)
  have hMbound : ∀ L < T, (L.divisors.card + 1) ^ K ≤ M := by
    intro L hL
    have hLR : (L : ℝ) + 1 ≤ 4 * x ^ 48 := by
      have h0 : (L : ℝ) + 1 ≤ T := by exact_mod_cast hL
      have h2 : (1 : ℝ) ≤ x ^ 32 := one_le_pow₀ hx1
      have h3 : x ^ 32 ≤ x ^ 48 := pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    have hnat : (L.divisors.card + 1) ^ k ≤ 2 ^ k * B * (L + 1) := by
      by_cases h0 : L.divisors.card = 0
      · rw [h0]; simp
        exact Nat.one_le_iff_ne_zero.1 (Nat.mul_pos (Nat.mul_pos (by positivity) hB1)
          (Nat.succ_pos L)) |> Nat.pos_of_ne_zero
      · calc (L.divisors.card + 1) ^ k ≤ (2 * L.divisors.card) ^ k :=
            Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * L.divisors.card ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (B * L) := Nat.mul_le_mul_left _ (tau_pow_le k hk1 L)
          _ ≤ 2 ^ k * B * (L + 1) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have hreal : (((L.divisors.card + 1) ^ K : ℕ) : ℝ) ≤ D * x ^ 3 := by
      refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (by positivity) ?_
      have h1 : (((L.divisors.card + 1) ^ k : ℕ) : ℝ) ≤ ((2 ^ k * B * (L + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h2 : D ≤ D ^ 16 := le_self_pow₀ hD1 (by norm_num)
      calc ((((L.divisors.card + 1) ^ K : ℕ) : ℝ)) ^ 16
          = (((L.divisors.card + 1) ^ k : ℕ) : ℝ) := by rw [hk, pow_mul]; push_cast; ring
        _ ≤ ((2 ^ k * B * (L + 1) : ℕ) : ℝ) := h1
        _ = (2 : ℝ) ^ k * B * ((L : ℝ) + 1) := by push_cast; ring
        _ ≤ (2 : ℝ) ^ k * B * (4 * x ^ 48) :=
            mul_le_mul_of_nonneg_left hLR (by positivity)
        _ = D * x ^ 48 := by rw [hDdef]; ring
        _ ≤ D ^ 16 * x ^ 48 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (D * x ^ 3) ^ 16 := by ring
    exact Nat.le_floor hreal
  have henc := enc_count N Y K T S M hY2 hMbound
  have hexc := exc_count N Y hYpos
  -- bad set inclusion
  have hsub : (Finset.Icc 1 N).filter (fun d => (carmichael d) ^ 3 < d ^ 2) ⊆
      (Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8) ∪
      (Finset.Icc 1 N).filter (fun d => carmichael d < T ∧ smoothPart Y d ≤ S) := by
    intro d hd
    obtain ⟨hdI, hdbad⟩ := Finset.mem_filter.1 hd
    have hdN := (Finset.mem_Icc.1 hdI).2
    by_cases hs : N < smoothPart Y d ^ 8
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hdI, hs⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hdI, ?_, ?_⟩)
      · have h1 : (carmichael d) ^ 3 < N ^ 2 :=
          lt_of_lt_of_le hdbad (Nat.pow_le_pow_left hdN 2)
        have h2 : (((carmichael d) ^ 3 : ℕ) : ℝ) < ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        have h3 : (carmichael d : ℝ) < x ^ 32 := by
          refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
          calc (carmichael d : ℝ) ^ 3 < (N : ℝ) ^ 2 := h2
            _ = (x ^ 32) ^ 3 := by rw [← hx48]; ring
        have h4 : (carmichael d : ℝ) < T := lt_of_lt_of_le h3 (Nat.le_ceil _)
        exact_mod_cast h4
      · have h1 : smoothPart Y d ^ 8 ≤ N := by omega
        have h2 : ((smoothPart Y d ^ 8 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        push_cast at h2
        refine Nat.le_floor (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_)
        calc (smoothPart Y d : ℝ) ^ 8 ≤ N := h2
          _ = (x ^ 6) ^ 8 := by rw [← hx48]; ring
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((Finset.Icc 1 N).filter (fun d => (carmichael d) ^ 3 < d ^ 2)).card : ℝ)
      ≤ (((Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8)).card : ℝ)
        + (T : ℝ) * S * M := by
    have h1 : (((Finset.Icc 1 N).filter (fun d => (carmichael d) ^ 3 < d ^ 2)).card : ℝ)
      ≤ ((((Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8)).card
        + T * S * M : ℕ) : ℝ) := by exact_mod_cast hcard.trans (Nat.add_le_add_left henc _)
    push_cast at h1
    exact h1
  -- exceptional part
  have he : (((Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8)).card : ℝ)
      ≤ η / 2 * N := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have h1 : Real.log Y ≤ Real.log N / K := by
      rw [le_div_iff₀ hKpos]; linarith
    have h2 : 16 / (K : ℝ) ≤ η / 4 := by
      rw [div_le_iff₀ hKpos]
      have := (div_le_iff₀ hη).1 hKη
      linarith
    have h3 : 16 * Real.log 4 ≤ η / 4 * Real.log N := by
      have := (div_le_iff₀ hη).1 hlogN
      linarith
    have h4 : (((Finset.Icc 1 N).filter (fun d => N < smoothPart Y d ^ 8)).card : ℝ)
        * Real.log N ≤ η / 2 * N * Real.log N := by
      calc _ ≤ 16 * N * (Real.log Y + Real.log 4) := hexc
        _ ≤ 16 * N * (Real.log N / K + Real.log 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = N * (16 / (K : ℝ) * Real.log N + 16 * Real.log 4) := by ring
        _ ≤ N * (η / 4 * Real.log N + η / 4 * Real.log N) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right h2 hlogNpos.le) h3) hNpos.le
        _ = η / 2 * N * Real.log N := by ring
    exact le_of_mul_le_mul_right h4 hlogNpos
  -- encoded part
  have hen : (T : ℝ) * S * M ≤ η / 2 * N := by
    have h1 : (T : ℝ) * S * M ≤ 2 * x ^ 32 * x ^ 6 * (D * x ^ 3) :=
      mul_le_mul (mul_le_mul hTR hSR (Nat.cast_nonneg _) (by positivity)) hMR
        (Nat.cast_nonneg _) (by positivity)
    have h2 : 4 * D ≤ η * x := by
      have := (div_le_iff₀ hη).1 hxD
      linarith
    have h3 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
    have h4 : 4 * D ≤ η * x ^ 7 := h2.trans (mul_le_mul_of_nonneg_left h3 hη.le)
    calc (T : ℝ) * S * M ≤ 2 * x ^ 32 * x ^ 6 * (D * x ^ 3) := h1
      _ = x ^ 41 * (4 * D) / 2 := by ring
      _ ≤ x ^ 41 * (η * x ^ 7) / 2 := by
          have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ x ^ 41)
          linarith
      _ = η / 2 * x ^ 48 := by ring
      _ = η / 2 * N := by rw [hx48]
  linarith

end MO435062

theorem OMA.solution : type_of% @OMA.S_mo_435062.main := by
  classical
  refine ⟨3 / 4, by norm_num, by norm_num, (4 : ℝ) ^ 64, by positivity, ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N0, hN0⟩ := MO435062.bad_bound (η / 2) (by positivity)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hbad := hN0 N (by omega)
  set P : ℕ → Prop := fun d => OMA.S_mo_435062.weightedCount d
    ≤ (4 : ℝ) ^ 64 * (ArithmeticFunction.carmichael d : ℝ) ^ (3 / 4 : ℝ) with hP
  have hsub : Finset.Icc 1 N ⊆ (Finset.Icc 1 N).filter P ∪
      (Finset.Icc 1 N).filter
        (fun d => (ArithmeticFunction.carmichael d) ^ 3 < d ^ 2) := by
    intro d hd
    by_cases hg : (ArithmeticFunction.carmichael d) ^ 3 < d ^ 2
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hd, hg⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, ?_⟩)
      have hd0 : d ≠ 0 := by have := Finset.mem_Icc.1 hd; omega
      exact MO435062.good_of d hd0 (by omega)
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc1
  have hc2 : ((Finset.Icc 1 N).filter P).card ≤ N := by
    have := Finset.card_filter_le (Finset.Icc 1 N) P
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  have hc1R : (N : ℝ) ≤ (((Finset.Icc 1 N).filter P).card : ℝ) +
      (((Finset.Icc 1 N).filter
        (fun d => (ArithmeticFunction.carmichael d) ^ 3 < d ^ 2)).card : ℝ) := by
    exact_mod_cast hc1
  have hc2R : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ N := by exact_mod_cast hc2
  have hprop : OMA.S_mo_435062.proportion P N = (((Finset.Icc 1 N).filter P).card : ℝ) / N := by
    unfold OMA.S_mo_435062.proportion
    congr!
  rw [hprop, Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
    nlinarith
