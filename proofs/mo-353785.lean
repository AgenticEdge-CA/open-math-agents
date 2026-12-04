import OMAStatements.S_mo_353785

open OMA.S_mo_353785 MeasureTheory Filter Set
open scoped Topology BigOperators

noncomputable section

private def phase : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private lemma phase_ne : phase ≠ 0 := by
  unfold phase
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private def character (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * phase * x)

private def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, character (-n) x * f x

private def wave (k : ℕ) (x : ℝ) : ℂ := sqw ((k : ℝ) * x)

private lemma character_add_arg (n : ℤ) (x y : ℝ) :
    character n (x + y) = character n x * character n y := by
  simp [character, mul_add, Complex.exp_add]

private lemma character_add_index (n m : ℤ) (x : ℝ) :
    character (n + m) x = character n x * character m x := by
  simp [character, add_mul, Complex.exp_add]

private lemma character_one (n : ℤ) : character n 1 = 1 := by
  simp [character, phase]

private lemma character_periodic (n : ℤ) : Function.Periodic (character n) 1 := by
  intro x
  rw [character_add_arg, character_one, mul_one]

private lemma character_norm (n : ℤ) (x : ℝ) : ‖character n x‖ = 1 := by
  rw [character, Complex.norm_exp]
  simp [phase, Complex.mul_re, Complex.mul_im]

private lemma character_continuous (n : ℤ) : Continuous (character n) := by
  unfold character
  fun_prop

private lemma measurable_sqw : Measurable sqw := by
  unfold sqw
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  · exact measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_fract)
      measurable_const measurable_const

private lemma wave_measurable (k : ℕ) : Measurable (wave k) :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_sqw.comp (measurable_const.mul measurable_id))

private lemma wave_norm (k : ℕ) (x : ℝ) : ‖wave k x‖ ≤ 1 := by
  simp only [wave, sqw, Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma wave_periodic (k : ℕ) (hk : k ≠ 0) :
    Function.Periodic (wave k) (1 / (k : ℝ)) := by
  intro x
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have h : (k : ℝ) * (x + 1 / (k : ℝ)) = (k : ℝ) * x + 1 := by
    rw [mul_add, mul_one_div_cancel hkr]
  change (↑(sqw ((k : ℝ) * (x + 1 / (k : ℝ)))) : ℂ) = ↑(sqw ((k : ℝ) * x))
  rw [h]
  simp only [sqw, Int.fract_add_one]

private lemma wave_integrable (n : ℤ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => character n x * wave k x) volume a b := by
  let : IsFiniteMeasure (volume.restrict (uIcc a b)) := by rw [Set.uIcc]; infer_instance
  apply (IntegrableOn.intervalIntegrable ?_)
  apply Integrable.of_bound
    (((character_continuous n).measurable.mul (wave_measurable k)).aestronglyMeasurable) 1
  exact ae_of_all _ fun x => by
    change ‖character n x * wave k x‖ ≤ 1
    rw [norm_mul, character_norm, one_mul]
    exact wave_norm k x

private lemma coeff_eq_fourier (f : ℝ → ℂ) (n : ℤ) :
    coeff f n = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [fourier_coe_apply, smul_eq_mul]
  unfold character phase
  congr 2
  push_cast
  ring

private lemma exp_half (n : ℤ) :
    character n (1 / 2) = if Odd n then -1 else 1 := by
  have h : character n (1 / 2) = (-1 : ℂ) ^ n := by
    unfold character phase
    rw [show ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [h]
  rcases Int.even_or_odd n with he | ho
  · rw [if_neg (Int.not_odd_iff_even.mpr he)]
    exact he.neg_one_zpow
  · rw [if_pos ho]
    exact ho.neg_one_zpow

private lemma coeff_base (n : ℤ) :
    coeff (wave 1) n = if Odd n then 4 / ((n : ℂ) * phase) else 0 := by
  have hleft : (∫ x in (0 : ℝ)..(1 / 2), character (-n) x * wave 1 x) =
      ∫ x in (0 : ℝ)..(1 / 2), character (-n) x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have h := Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩
    simp only [wave, Nat.cast_one, one_mul, sqw, h, if_pos (show 0 < x ∧ x < 1 / 2 from ⟨hx.1, hx.2⟩), Complex.ofReal_one, mul_one]
  have hright : (∫ x in (1 / 2 : ℝ)..1, character (-n) x * wave 1 x) =
      -(∫ x in (1 / 2 : ℝ)..1, character (-n) x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have h := Int.fract_eq_self.mpr ⟨by linarith [hx.1], hx.2⟩
    simp only [wave, Nat.cast_one, one_mul, sqw, h,
      if_neg (show ¬ (0 < x ∧ x < 1 / 2) from fun H => hx.1.not_gt H.2), if_pos hx.1,
      Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]
  rw [coeff, ← intervalIntegral.integral_add_adjacent_intervals
    (wave_integrable (-n) 1 0 (1 / 2)) (wave_integrable (-n) 1 (1 / 2) 1), hleft, hright]
  by_cases hn : n = 0
  · subst n
    norm_num [character]
  · have hu : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc : ((-n : ℤ) : ℂ) * phase ≠ 0 := by push_cast; exact mul_ne_zero (neg_ne_zero.mpr hu) phase_ne
    have hint (a b : ℝ) : (∫ x in a..b, character (-n) x) =
        (character (-n) b - character (-n) a) / (((-n : ℤ) : ℂ) * phase) := by
      exact integral_exp_mul_complex hc
    rw [hint, hint, character_one, exp_half, show character (-n) 0 = 1 by simp [character]]
    simp only [odd_neg]
    split_ifs <;> push_cast <;> field_simp <;> ring

private lemma coeff_wave_mul (k : ℕ) (hk : k ≠ 0) (m : ℤ) :
    coeff (wave k) ((k : ℤ) * m) = coeff (wave 1) m := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  let f := fun x => character (-m) x * wave 1 x
  have hp : Function.Periodic f 1 := by
    intro x
    have hw := wave_periodic 1 (by decide) x
    norm_num at hw
    change character (-m) (x + 1) * wave 1 (x + 1) = _
    rw [character_periodic _ x, hw]
  have h : (fun x => character (-((k : ℤ) * m)) x * wave k x) =
      fun x => f ((k : ℝ) * x) := by
    funext x
    dsimp [f]
    congr 1
    · unfold character
      congr 1
      push_cast
      ring
    · simp [wave]
  rw [coeff, h, intervalIntegral.integral_comp_mul_left f hkr, mul_zero, mul_one]
  have hi := hp.intervalIntegral_add_zsmul_eq (k : ℤ) 0 (wave_integrable (-m) 1)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hi
  rw [hi, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
    inv_mul_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast hk), one_mul]
  rfl

-- Translation by one wavelength kills frequencies outside the multiples of k.
private lemma coeff_wave_zero (k : ℕ) (hk : k ≠ 0) (n : ℤ) (hn : ¬ (k : ℤ) ∣ n) :
    coeff (wave k) n = 0 := by
  let f := fun x => character (-n) x * wave k x
  let t : ℝ := 1 / (k : ℝ)
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have ht : (k : ℝ) * t = 1 := by simp [t, hkr]
  have hp : Function.Periodic f 1 := by
    intro x
    have hw := (wave_periodic k hk).nsmul k x
    change wave k (x + k • t) = _ at hw
    rw [nsmul_eq_mul, ht] at hw
    change character (-n) (x + 1) * wave k (x + 1) = _
    rw [character_periodic _ x, hw]
  have hshift (x : ℝ) : f (x + t) = character (-n) t * f x := by
    change character (-n) (x + t) * wave k (x + t) = _
    rw [character_add_arg, wave_periodic k hk x]
    dsimp [f]
    ring
  have h := hp.intervalIntegral_add_eq t 0
  have ht' := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) f t
  rw [zero_add] at ht'
  rw [zero_add, add_comm t 1, ← ht'] at h
  simp_rw [hshift, intervalIntegral.integral_const_mul] at h
  have hne : character (-n) t ≠ 1 := by
    intro he
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp he
    have heq : (-(n : ℂ)) = (j : ℂ) * (k : ℂ) := by
      apply (mul_right_cancel₀ phase_ne)
      have hh : ((-(n : ℂ)) * phase) * (k : ℂ)⁻¹ = (j : ℂ) * phase := by
        simpa [phase, t, div_eq_mul_inv] using hj
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      calc
        -(n : ℂ) * phase = (((-(n : ℂ)) * phase) * (k : ℂ)⁻¹) * (k : ℂ) := by
          rw [mul_assoc, inv_mul_cancel₀ hkC, mul_one]
        _ = (j : ℂ) * (k : ℂ) * phase := by rw [hh]; ring
    have hij : -n = j * (k : ℤ) := by exact_mod_cast heq
    apply hn
    refine ⟨-j, ?_⟩
    calc n = -(-n) := by simp
      _ = (k : ℤ) * -j := by rw [hij]; ring
  change (∫ x in (0 : ℝ)..1, f x) = 0
  exact (mul_eq_zero.mp (show (character (-n) t - 1) * (∫ x in (0 : ℝ)..1, f x) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private def base (n : ℤ) : ℂ := if Odd n then 4 / ((n : ℂ) * phase) else 0

private lemma wave_weighted_coeff (k : ℕ) (hk : Odd k) (n : ℤ) :
    (k : ℂ)⁻¹ * coeff (wave k) n = if (k : ℤ) ∣ n then base n else 0 := by
  have hk0 : k ≠ 0 := by obtain ⟨j, hj⟩ := hk; omega
  by_cases h : (k : ℤ) ∣ n
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := h
    rw [coeff_wave_mul _ hk0, coeff_base, base]
    simp only [Int.odd_mul, show Odd (k : ℤ) by exact_mod_cast hk, true_and]
    split_ifs
    · simp [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  · rw [if_neg h, coeff_wave_zero _ hk0 _ h, mul_zero]

private lemma character_integral (n : ℤ) :
    (∫ x in (0 : ℝ)..1, character n x) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn, character]
  · have hc : (n : ℂ) * phase ≠ 0 := mul_ne_zero (by exact_mod_cast hn) phase_ne
    calc
      _ = (character n 1 - character n 0) / ((n : ℂ) * phase) :=
        integral_exp_mul_complex hc
      _ = 0 := by simp [character_one, show character n 0 = 1 by simp [character]]

private def fundamental (x : ℝ) : ℂ := ((4 / Real.pi * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)

private lemma fundamental_eq (x : ℝ) :
    fundamental x = (4 / phase) * (character 1 x - character (-1) x) := by
  unfold fundamental character phase
  push_cast
  rw [Complex.sin]
  have h : (-(2 * (Real.pi : ℂ) * (x : ℂ))) * Complex.I =
      (-1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) := by ring
  have h' : 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := by ring
  rw [h, h', show (-1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
    -(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) by ring, one_mul]
  generalize Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) = a
  generalize Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = b
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  linear_combination (a - b) * Complex.I_sq

private lemma coeff_fundamental (n : ℤ) :
    coeff fundamental n = base n * (if n.natAbs = 1 then 1 else 0) := by
  have h (x : ℝ) : character (-n) x * fundamental x =
      (4 / phase) * (character (-n + 1) x - character (-n + -1) x) := by
    rw [fundamental_eq, character_add_index, character_add_index]
    ring
  simp only [coeff, h, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub ((character_continuous _).intervalIntegrable 0 1)
    ((character_continuous _).intervalIntegrable 0 1), character_integral, character_integral]
  by_cases hp : n = 1
  · subst n
    norm_num [base, show Odd (1 : ℤ) from odd_one]
  by_cases hm : n = -1
  · subst n
    norm_num [base, show Odd (-1 : ℤ) from odd_neg_one]
    ring
  have hn : n.natAbs ≠ 1 := by omega
  simp [hn, show -n + 1 ≠ 0 by omega, show -n + -1 ≠ 0 by omega]

private def μC (k : ℕ) : ℂ := (ArithmeticFunction.moebius k : ℂ)

private def weight (k : ℕ) : ℂ := μC k * (k : ℂ)⁻¹

private def errorWave (M : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ Finset.range M, weight (2 * m + 1) * wave (2 * m + 1) x - fundamental x

private lemma errorWave_eq (M : ℕ) (x : ℝ) :
    errorWave M x = ((partialSum M x - 4 / Real.pi * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) := by
  simp only [errorWave, partialSum, fundamental, Complex.ofReal_sub, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight, μC, wave, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  push_cast
  ring

private lemma fundamental_continuous : Continuous fundamental := by
  unfold fundamental
  fun_prop

private lemma errorWave_memLp (M : ℕ) :
    MemLp (errorWave M) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hw (i : ℕ) : MemLp (fun x => weight (2 * i + 1) * wave (2 * i + 1) x) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (MemLp.of_bound (wave_measurable _).aestronglyMeasurable 1
      (ae_of_all _ (wave_norm _))).const_smul (weight (2 * i + 1))
  have hf : MemLp fundamental 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound fundamental_continuous.aestronglyMeasurable ‖(4 / Real.pi : ℝ)‖ ?_
    exact ae_of_all _ fun x => by
      rw [fundamental, Complex.norm_real, norm_mul]
      nth_rw 2 [← mul_one ‖(4 / Real.pi : ℝ)‖]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)
  exact (memLp_finsetSum _ (fun i _ => hw i)).sub hf

private lemma coeff_error_expand (M : ℕ) (n : ℤ) :
    coeff (errorWave M) n =
      (∑ m ∈ Finset.range M, if ((2 * m + 1 : ℕ) : ℤ) ∣ n then
        μC (2 * m + 1) * base n else 0) - coeff fundamental n := by
  let f := fun m x => weight (2 * m + 1) * (character (-n) x * wave (2 * m + 1) x)
  have hf (i : ℕ) : IntervalIntegrable (f i) volume 0 1 :=
    (wave_integrable (-n) (2 * i + 1) 0 1).const_mul _
  have hfund : IntervalIntegrable (fun x => character (-n) x * fundamental x) volume 0 1 :=
    ((character_continuous _).mul fundamental_continuous).intervalIntegrable 0 1
  have h (x : ℝ) : character (-n) x * errorWave M x =
      (∑ m ∈ Finset.range M, f m x) - character (-n) x * fundamental x := by
    simp only [f, errorWave, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [coeff, h]
  have hfSum : IntervalIntegrable (fun x => ∑ i ∈ Finset.range M, f i x) volume 0 1 := by
    have he : (∑ i ∈ Finset.range M, f i) = fun x => ∑ i ∈ Finset.range M, f i x := by
      funext x
      exact Finset.sum_apply x (Finset.range M) f
    rw [← he]
    exact IntervalIntegrable.sum _ (fun i _ => hf i)
  rw [intervalIntegral.integral_sub hfSum hfund,
    intervalIntegral.integral_finsetSum (fun i _ => hf i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [f, intervalIntegral.integral_const_mul, weight, mul_assoc]
  change μC _ * ((↑(2 * i + 1) : ℂ)⁻¹ * coeff (wave (2 * i + 1)) n) = _
  rw [wave_weighted_coeff _ ⟨i, by ring⟩]
  split_ifs <;> simp

private lemma odd_natAbs_iff (n : ℤ) : Odd n.natAbs ↔ Odd n := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    change Odd (n + 1) ↔ Odd (Int.negSucc n)
    rw [show Int.negSucc n = -(((n + 1 : ℕ) : ℤ)) by omega]
    exact (show Odd (n + 1) ↔ Odd (((n + 1 : ℕ) : ℤ)) by exact_mod_cast Iff.rfl).trans odd_neg.symm

private lemma dvd_natAbs_iff (k : ℕ) (n : ℤ) : k ∣ n.natAbs ↔ (k : ℤ) ∣ n := by
  cases n with
  | ofNat n => exact Int.natCast_dvd_natCast.symm
  | negSucc n =>
    rw [show Int.negSucc n = -(((n + 1 : ℕ) : ℤ)) by omega, dvd_neg]
    exact Int.natCast_dvd_natCast.symm

private lemma coeff_error_partial (M : ℕ) (n : ℤ) :
    coeff (errorWave M) n =
      base n * (∑ d ∈ n.natAbs.divisors.filter (· < 2 * M + 1), μC d) -
        coeff fundamental n := by
  rw [coeff_error_expand]
  by_cases hn : Odd n
  · have hpos : n.natAbs ≠ 0 := by
      intro h
      have h' : n = 0 := by omega
      simp [h'] at hn
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_bij (fun i _ => 2 * i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range, ← dvd_natAbs_iff] at hi
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi.2, hpos⟩, by omega⟩
    · intro i _ j _ h
      omega
    · intro d hd
      obtain ⟨hdv, hlt⟩ := Finset.mem_filter.mp hd
      have hD := Nat.dvd_of_mem_divisors hdv
      obtain ⟨q, hq⟩ := hD
      have hn' := (odd_natAbs_iff n).mpr hn
      rw [hq, Nat.odd_mul] at hn'
      obtain ⟨i, hi⟩ := hn'.1
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      exact (dvd_natAbs_iff _ _).mp (hi ▸ Nat.dvd_of_mem_divisors hdv)
    · intro i _
      exact mul_comm _ _
  · simp [base, hn]

private lemma sum_mobius (k : ℕ) :
    (∑ d ∈ k.divisors, μC d) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f k)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  change ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * ArithmeticFunction.zeta) k = _ at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

private def tail (M k : ℕ) : ℂ :=
    ∑ d ∈ k.divisors.filter (2 * M + 1 ≤ ·), μC d

-- Möbius inversion leaves only divisors omitted by the truncation.
private lemma coeff_error_tail (M : ℕ) (n : ℤ) :
    coeff (errorWave M) n = -(base n * tail M n.natAbs) := by
  rw [coeff_error_partial, coeff_fundamental, ← sum_mobius]
  have h := Finset.sum_filter_add_sum_filter_not n.natAbs.divisors (· < 2 * M + 1) μC
  simp only [not_lt] at h
  rw [← h, tail]
  ring

private lemma norm_tail_le (M k : ℕ) : ‖tail M k‖ ≤ (k.divisors.card : ℝ) := by
  unfold tail
  calc
    ‖∑ d ∈ k.divisors.filter (2 * M + 1 ≤ ·), μC d‖ ≤
        ∑ d ∈ k.divisors.filter (2 * M + 1 ≤ ·), ‖μC d‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ k.divisors.filter (2 * M + 1 ≤ ·), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      rw [μC, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _

private lemma tail_zero (M k : ℕ) (h : k ≤ M) : tail M k = 0 := by
  unfold tail
  have he : k.divisors.filter (2 * M + 1 ≤ ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd, hl⟩ := Finset.mem_filter.mp hd
    have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)
    omega
  rw [he, Finset.sum_empty]

private lemma card_divisors_bound (n : ℕ) :
    n.divisors.card ≤ 2 * n.sqrt := by
  have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
    simpa using (Nat.sum_divisorsAntidiagonal (n := n) (fun _ _ => (1 : ℕ)))
  rw [← hcard]
  let s := Finset.Icc 1 n.sqrt
  let f : ℕ × ℕ → ℕ × Bool := fun p =>
    if p.1 ≤ n.sqrt then (p.1, false) else (p.2, true)
  calc
    n.divisorsAntidiagonal.card ≤ (s ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro p hp
        have hp' := Nat.mem_divisorsAntidiagonal.mp hp
        have h₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
        have h₂ := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
        simp only [f]
        split_ifs with h
        · simp [s, Nat.one_le_iff_ne_zero.mpr h₁, h]
        · have hb := (Nat.le_sqrt_of_eq_mul hp'.1.symm).resolve_left h
          simp [s, Nat.one_le_iff_ne_zero.mpr h₂, hb]
      · intro p hp q hq he
        have hp' := Nat.mem_divisorsAntidiagonal.mp hp
        have hq' := Nat.mem_divisorsAntidiagonal.mp hq
        have h₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
        have h₂ := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
        dsimp only [f] at he
        split_ifs at he <;> simp_all only [Prod.mk.injEq, and_true, Bool.false_eq_true,
          Bool.true_eq_false, and_false]
        · apply Prod.ext he
          exact mul_left_cancel₀ h₁ (by simpa only [← he] using hp'.1.trans hq'.1.symm)
        · apply Prod.ext _ he
          exact mul_right_cancel₀ h₂ (by simpa only [← he] using hp'.1.trans hq'.1.symm)
    _ = 2 * n.sqrt := by simp [s, Nat.card_Icc]; omega

private def major (k : ℕ) : ℝ :=
    (k.divisors.card : ℝ) * (1 / (k : ℝ) ^ (3 / 2 : ℝ))

-- Group the product of two convergent p-series by the product of their indices.
private lemma summable_major_nat : Summable major := by
  let p := fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hp : Summable p := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hp' : Summable (fun n : ℕ+ => p n) := hp.subtype _
  have hprod : Summable (fun x : ℕ+ × ℕ+ => p x.1 * p x.2) :=
    (summable_prod_of_nonneg (fun _ => by dsimp [p]; positivity)).mpr
      ⟨fun x => hp'.mul_left (p x), by simp_rw [tsum_mul_left]; exact hp'.mul_right _⟩
  have hs : Summable (fun x : Σ n : ℕ+, {z // z ∈ (n : ℕ).divisorsAntidiagonal} => p x.1) := by
    apply sigmaAntidiagonalEquivProd.symm.summable_iff.mp
    convert hprod using 1
    ext x
    change p ((sigmaAntidiagonalEquivProd.symm x).1 : ℕ) = _
    rw [sigmaAntidiagonalEquivProd_symm_apply_fst]
    simp only [p, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
    rw [mul_inv]
    rfl
  rw [summable_sigma_of_nonneg (fun x => by dsimp [p]; positivity)] at hs
  have hpos : Summable (fun n : ℕ+ => major n) := by
    convert hs.2 using 1
    ext n
    have hcard : (n : ℕ).divisorsAntidiagonal.card = (n : ℕ).divisors.card := by
      simpa using Nat.sum_divisorsAntidiagonal (n := (n : ℕ)) (fun _ _ => (1 : ℕ))
    simp [major, p, tsum_fintype, hcard, nsmul_eq_mul]
  have hshift := (Equiv.summable_iff (Equiv.pnatEquivNat).symm).mpr hpos
  exact (summable_nat_add_iff 1).mp (by simpa [Function.comp_def, Equiv.pnatEquivNat] using hshift)

private lemma summable_major_int : Summable (fun n : ℤ => major n.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  simpa using And.intro summable_major_nat summable_major_nat

private lemma norm_base_le (n : ℤ) :
    ‖base n‖ ≤ (4 / ‖phase‖) / (n.natAbs : ℝ) := by
  unfold base
  split_ifs
  · have hn : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      rw [← Int.natCast_natAbs, Int.cast_natCast]
    rw [norm_div, norm_mul, hn]
    simp [div_div, mul_comm]
  · rw [norm_zero]
    positivity

private lemma coefficient_bound (M : ℕ) (n : ℤ) :
    ‖coeff (errorWave M) n‖ ^ 2 ≤ (2 * (4 / ‖phase‖) ^ 2) * major n.natAbs := by
  let k := n.natAbs
  let D : ℝ := (k.divisors.card : ℝ)
  let C : ℝ := 4 / ‖phase‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hb : ‖coeff (errorWave M) n‖ ≤ C / (k : ℝ) * D := by
    rw [coeff_error_tail, norm_neg, norm_mul]
    exact mul_le_mul (norm_base_le n) (norm_tail_le M k) (norm_nonneg _) (by positivity)
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, div_zero, zero_mul] at hb
    have hz := le_antisymm hb (norm_nonneg _)
    simp [hz, show n.natAbs = 0 from hk, major]
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hs : ((k.sqrt : ℕ) : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hk'.le]
    exact_mod_cast Nat.sqrt_le' k
  have hD : D ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      D ≤ 2 * (k.sqrt : ℝ) := by
        dsimp [D]
        exact_mod_cast card_divisors_bound k
      _ ≤ _ := by gcongr
  have hpow : (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) =
      (k : ℝ) ^ 2 := by
    rw [← Real.rpow_add hk', show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num]
    norm_cast
  calc
    ‖coeff (errorWave M) n‖ ^ 2 ≤ (C / (k : ℝ) * D) ^ 2 := by gcongr
    _ = C ^ 2 * D * D / (k : ℝ) ^ 2 := by ring
    _ ≤ C ^ 2 * D * (2 * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) ^ 2 := by gcongr
    _ = _ := by
      change _ = (2 * C ^ 2) * (D * (1 / (k : ℝ) ^ (3 / 2 : ℝ)))
      rw [← hpow]
      field_simp [(Real.rpow_pos_of_pos hk' _).ne']

theorem OMA.solution : type_of% @OMA.S_mo_353785.main := by
  have hparseval (M : ℕ) :
      (∑' n : ℤ, ‖coeff (errorWave M) n‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / Real.pi * Real.sin (2 * Real.pi * x)) ^ 2 := by
    simpa only [coeff_eq_fourier, sub_zero, inv_one, one_smul, errorWave_eq,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      tsum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (errorWave_memLp M)
  simp_rw [← hparseval]
  have hs := tendsto_tsum_of_dominated_convergence
    (summable_major_int.mul_left (2 * (4 / ‖phase‖) ^ 2))
    (f := fun M n => ‖coeff (errorWave M) n‖ ^ 2) (g := fun _ => (0 : ℝ))
    (fun n => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n.natAbs] with M hM
      rw [coeff_error_tail, tail_zero M n.natAbs hM, mul_zero, neg_zero, norm_zero]
      norm_num)
    (Eventually.of_forall fun M n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact coefficient_bound M n)
  simpa using hs
