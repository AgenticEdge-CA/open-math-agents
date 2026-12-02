import OMAStatements.S_mo_453452

open PowerSeries Filter Finset
open scoped Topology BigOperators

private theorem coeff_repeated {p : ℕ} (hp : p.Prime)
    (f : PowerSeries (ZMod p)) (q r : ℕ) (hr : r < p) :
    coeff (p * q + r) ((∑ j ∈ range p, X ^ j) * f ^ p) = coeff q f := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : f ^ p = f.expand p hp.ne_zero := by
    have h := MvPowerSeries.map_frobenius_expand p hp.ne_zero (f := f)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
    exact h.symm
  rw [hfrob, sum_mul, map_sum]
  refine (sum_eq_single r ?_ ?_).trans ?_
  · intro j hj hjr
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · apply coeff_expand_of_not_dvd
      rintro ⟨k, hk⟩
      have hjp := mem_range.mp hj
      have hn : p * q + r = p * k + j := by omega
      have hmod := congrArg (fun n : ℕ => n % p) hn
      rw [add_comm (p * q), add_comm (p * k), Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hjp] at hmod
      exact hjr hmod.symm
    · rfl
  · intro h
    exact (h (mem_range.mpr hr)).elim
  · rw [coeff_X_pow_mul, coeff_expand_mul]

open OMA.S_mo_453452 (countValue)

private theorem count_repeated {p : ℕ} (hp : 0 < p)
    (f h : PowerSeries (ZMod p)) (hc : ∀ n, coeff n h = coeff (n / p) f)
    (a : ZMod p) (q : ℕ) :
    ∀ r ≤ p, countValue h a (p * q + r) =
      (p : ℝ) * countValue f a q + (r : ℝ) * (if coeff q f = a then 1 else 0) := by
  have step (k r : ℕ) (hr : r < p) :
      countValue h a (p * k + (r + 1)) =
        countValue h a (p * k + r) + (if coeff k f = a then 1 else 0) := by
    have hd : (p * k + r) / p = k := by
      rw [add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
    rw [← add_assoc]
    simp only [countValue, sum_range_succ, hc, hd]
  have extend (k : ℕ) (hk : countValue h a (p * k) = (p : ℝ) * countValue f a k) :
      ∀ r ≤ p, countValue h a (p * k + r) =
        (p : ℝ) * countValue f a k + (r : ℝ) * (if coeff k f = a then 1 else 0) := by
    intro r
    induction r with
    | zero => simpa using fun (_ : 0 ≤ p) => hk
    | succ r ih =>
      intro hr
      rw [step k r (by omega), ih (by omega), Nat.cast_succ]
      ring
  apply extend
  induction q with
  | zero => simp [countValue]
  | succ q ih =>
    rw [Nat.mul_succ, extend q ih p le_rfl]
    simp only [countValue, sum_range_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _ hg
  have hg' : f * g = (∑ j ∈ range p, X ^ j) * f ^ p := by
    rw [hg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hc (n : ℕ) : coeff n (f * g) = coeff (n / p) f := by
    rw [hg']
    calc
      _ = coeff (p * (n / p) + n % p) ((∑ j ∈ range p, X ^ j) * f ^ p) := by
        rw [add_comm, Nat.mod_add_div]
      _ = _ := coeff_repeated hp f _ _ (Nat.mod_lt n hp.pos)
  intro a
  let tail (n : ℕ) : ℝ := ((n % p : ℕ) : ℝ) * (if coeff (n / p) f = a then 1 else 0)
  have hmod : Tendsto (fun n : ℕ => ((n % p : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat hp.pos
  have htail : Tendsto (fun n : ℕ => tail n / (n : ℝ)) atTop (𝓝 0) := by
    apply Tendsto.squeeze tendsto_const_nhds hmod
    · intro n
      dsimp [tail]
      split_ifs <;> positivity
    · intro n
      dsimp [tail]
      split_ifs <;> simp only [mul_one, mul_zero, zero_div, le_refl] <;> positivity
  have hfq := (hf a).comp (Nat.tendsto_div_const_atTop hp.ne_zero)
  have hscale : Tendsto (fun n : ℕ => 1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmod
  have hlim := (hscale.mul hfq).add htail
  rw [one_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop p] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hp.pos.trans_le hn).ne'
  have hq0 : ((n / p : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos hn hp.pos).ne'
  have hdiv : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n p
  have hcount := count_repeated hp.pos f (f * g) hc a (n / p) (n % p) (Nat.mod_lt n hp.pos).le
  rw [Nat.div_add_mod] at hcount
  change (1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) *
    (countValue f a (n / p) / ((n / p : ℕ) : ℝ)) + tail n / (n : ℝ) =
    countValue (f * g) a n / (n : ℝ)
  rw [hcount]
  change _ = ((p : ℝ) * countValue f a (n / p) + tail n) / (n : ℝ)
  have hs : (1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) =
      (p : ℝ) * ((n / p : ℕ) : ℝ) / (n : ℝ) := by
    apply (eq_div_iff hn0).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn0]
    linarith
  rw [hs]
  field_simp

