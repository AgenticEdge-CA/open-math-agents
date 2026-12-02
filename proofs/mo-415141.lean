import OMAStatements.S_mo_415141

open OMA.S_mo_415141 Filter Finset PowerSeries
open scoped Topology

private lemma coeff_sum (n : ℕ) :
    coefficient n = ∑ k ∈ Icc 1 n, term n k := by
  apply sum_congr rfl
  intro k hk
  have h := (mem_Icc.mp hk).2
  simp [summand, coeff_C_mul, coeff_X_pow_mul', h, coeff_rescale,
    invOneSubPow, coeff_mk, Nat.add_sub_of_le h, term]; ring

private lemma term_nn (n k : ℕ) : 0 ≤ term n k := by
  have h : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold term
  positivity

private lemma term_pos {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    0 < term n k := by
  have h : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have hc := Nat.choose_pos hn
  unfold term
  positivity

private lemma shift_exp {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : x ≤ y + d * y) (m : ℕ) :
    x ^ m ≤ Real.exp ((m : ℝ) * d) * y ^ m := by
  rw [Real.exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ hx
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp d) hy.le]

-- Below the cutoff, the exponential factor suppresses each preceding term.
private lemma increasing_side (n k : ℕ) (hn : (k+1)*2^(k+1) ≤ n) :
    term n k ≤ (2 * Real.exp (-1))^(k+1) * term n (k+1) := by
  let q : ℝ := (2 : ℝ)⁻¹ ^ (k+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hhalf : q ≤ 1/2 := by
    dsimp [q]
    rw [pow_succ]
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ ≤ 1) (n := k)]
  have hprev : (2 : ℝ)⁻¹ ^ k = 2*q := by simp [q, pow_succ]; ring
  have hnk : k+1 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hn
  let m := n-(k+1)
  have hnk' : n-k = m+1 := by dsimp [m]; omega
  have hm : (m : ℝ) = n-(k+1:ℝ) := by dsimp [m]; rw [Nat.cast_sub hnk]; push_cast; rfl
  have hscale : (k+1:ℝ) ≤ n*q := by
    dsimp [q]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast hn
  have hmq : (k+1:ℝ)*(1-q) ≤ m*q := by rw [hm]; nlinarith
  have hchoose : (n.choose (k+1):ℝ)*(k+1) = n.choose k * (m+1:ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq n k).trans (by rw [hnk'])
  have hc : (n.choose k : ℝ) ≤ n.choose (k+1)*(2*q) := by
    apply le_of_mul_le_mul_right (a := (m+1:ℝ)) _ (by positivity)
    have h1 : (k+1:ℝ) ≤ (2*q)*(m+1) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ k+1 by positivity) (show 0 ≤ 1/2-q by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ n.choose (k+1) by positivity)]
  have hy : 0 < 1-q := by linarith
  have hx : 0 ≤ 1-2*q := by linarith
  have he := shift_exp hx hy (d := -q/(1-q)) (by field_simp; linarith) m
  have hex : (m:ℝ)*(-q/(1-q)) ≤ (k+1:ℝ)*(-1) := by
    rw [← mul_div_assoc, div_le_iff₀ hy]; nlinarith
  have hb : (1-2*q)^(m+1) ≤ (Real.exp (-1))^(k+1)*(1-q)^m := by
    calc
      _ ≤ (1-2*q)^m := by rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg hx m) hq.le]
      _ ≤ _ := he.trans (by
        rw [← Real.exp_nat_mul]
        push_cast
        gcongr)
  simp only [term, hnk', ← show n-(k+1) = m from rfl]
  change (n.choose k : ℝ) * ((2:ℝ)⁻¹^k)^k * (1-(2:ℝ)⁻¹^k)^(m+1) ≤
    _ * ((n.choose (k+1):ℝ)*q^(k+1)*(1-q)^m)
  rw [hprev]
  calc
    _ ≤ (n.choose (k+1)*(2*q))*(2*q)^k*((Real.exp (-1))^(k+1)*(1-q)^m) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

-- Above the cutoff, the decline of the prefactor dominates the exponential gain.
private lemma decreasing_side (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hn : n ≤ k*2^k) :
    term n (k+1) ≤ (Real.exp (1/2)/2)^k * term n k := by
  let q : ℝ := (2:ℝ)⁻¹ ^ k
  have hq : 0 < q := by dsimp [q]; positivity
  have hhalf : q ≤ 1/2 := by
    calc
      _ ≤ (2:ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = _ := by norm_num
  have hy : 0 < 1-q := by linarith
  let m := n-(k+1)
  have hnk : n-k = m+1 := by dsimp [m]; omega
  have hm : (m:ℝ) = n-(k+1:ℝ) := by dsimp [m]; rw [Nat.cast_sub hkn]; push_cast; rfl
  have hscale : (n:ℝ)*q ≤ k := by
    dsimp [q]
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have hc : (n.choose (k+1):ℝ)*q ≤ n.choose k := by
    have hchoose : (n.choose (k+1):ℝ)*(k+1) = n.choose k * (m+1:ℝ) := by
      exact_mod_cast (Nat.choose_succ_right_eq n k).trans (by rw [hnk])
    apply le_of_mul_le_mul_right (a := (k+1:ℝ)) _ (by positivity)
    have hs : (m+1:ℝ)*q ≤ k+1 := by rw [hm]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hq.le]
    nlinarith [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ n.choose k by positivity),
      congrArg (fun x : ℝ => x*q) hchoose]
  have he := shift_exp (show 0 ≤ 1-q/2 by linarith) hy (d := q/(2*(1-q)))
    (by field_simp; ring_nf; linarith) m
  have he' : (m:ℝ)*(q/(2*(1-q))) ≤ (k:ℝ)*(1/2) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [hm]
    nlinarith
  have hb : (1-q/2)^m ≤ (Real.exp (1/2))^k * (1-q)^m := by
    refine he.trans ?_
    rw [← Real.exp_nat_mul]
    gcongr
  have hbase : 1 ≤ 2*(1-q) := by linarith
  have hqnext : (2:ℝ)⁻¹^(k+1) = q/2 := by simp [q, pow_succ, div_eq_mul_inv]
  simp only [term, hqnext, hnk]
  change (n.choose (k+1):ℝ)*(q/2)^(k+1)*(1-q/2)^m ≤
    (Real.exp (1/2)/2)^k*((n.choose k:ℝ)*q^k*(1-q)^(m+1))
  calc
    _ = ((n.choose (k+1):ℝ)*q)*((q/2)^k/2)*(1-q/2)^m := by rw [pow_succ]; ring
    _ ≤ (n.choose k:ℝ)*((q/2)^k/2)*((Real.exp (1/2))^k*(1-q)^m) := by
      have hpos : 0 ≤ 1-q/2 := by linarith
      gcongr
    _ ≤ (n.choose k:ℝ)*((q/2)^k/2)*((Real.exp (1/2))^k*(1-q)^m)*(2*(1-q)) :=
      le_mul_of_one_le_right (by positivity) hbase
    _ = _ := by rw [pow_succ, div_pow, div_pow]; ring

-- Both adjacent-term bounds admit the same geometric majorant.
private noncomputable def rate : ℝ := 9/10

private lemma rate_nn : 0 ≤ rate := by norm_num [rate]
private lemma rate_lt : rate < 1 := by norm_num [rate]
private lemma rate_pow {j : ℕ} (hj : 0 < j) : rate^j ≤ rate := by
  simpa using pow_le_pow_of_le_one rate_nn rate_lt.le (show 1 ≤ j from hj)

private lemma left_step {n k : ℕ} (hn : (k+1)*2^(k+1) ≤ n) :
    term n k ≤ rate^(k+1)*term n (k+1) := by
  refine (increasing_side n k hn).trans ?_
  have h : 2*Real.exp (-1) ≤ rate := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    dsimp [rate]
    linarith [Real.exp_one_gt_d9]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (term_nn _ _)

private lemma right_step {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ k*2^k) :
    term n (k+1) ≤ rate^k*term n k := by
  refine (decreasing_side n k hk hkn hn).trans ?_
  have h : Real.exp (1/2)/2 ≤ rate := by
    rw [Real.exp_half]
    have := Real.sq_sqrt (Real.exp_pos 1).le
    dsimp [rate]
    nlinarith [Real.exp_one_lt_three]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (term_nn _ _)

private lemma threshold_mono : Monotone (fun j : ℕ => j*2^j) :=
  fun _ _ h => Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)

private lemma left_tail (n j : ℕ) (hj : j*2^j ≤ n) :
    ∑ i ∈ Ico 1 j, term n i ≤ 10*rate^j*term n j := by
  induction j with
  | zero => simp [term_nn]
  | succ j ih =>
    by_cases hz : j = 0
    · subst j; simp; have := term_nn n 1; have := rate_nn; positivity
    have h := ih ((threshold_mono (Nat.le_succ j)).trans hj)
    rw [sum_Ico_succ_top (by omega : 1 ≤ j)]
    have hsmall := mul_le_mul_of_nonneg_right (rate_pow (by omega : 0 < j)) (term_nn n j)
    have hnext := left_step hj
    change rate^j * term n j ≤ (9/10)*term n j at hsmall
    linarith

private lemma right_sum (n j d : ℕ) (hk : 1 ≤ j) (hn : n ≤ j*2^j) (hd : j+d ≤ n) :
    ∑ i ∈ Ico j (j+d+1), term n i ≤ 10*term n j := by
  induction d generalizing j with
  | zero => simp; linarith [term_nn n j]
  | succ d ih =>
    have h := ih (j+1) (by omega) (hn.trans (threshold_mono (Nat.le_succ j))) (by omega)
    have step := right_step hk (by omega : j < n) hn
    have hsmall := mul_le_mul_of_nonneg_right (rate_pow hk) (term_nn n j)
    rw [sum_eq_sum_Ico_succ_bot (by omega : j < j+(d+1)+1)]
    rw [show j+(d+1)+1 = (j+1)+d+1 by omega]
    change rate^j * term n j ≤ (9/10)*term n j at hsmall
    linarith

private lemma right_tail {n j : ℕ} (hk : 1 ≤ j) (hkn : j ≤ n) (hn : n ≤ j*2^j) :
    ∑ i ∈ Ico (j+1) (n+1), term n i ≤ 10*rate^j*term n j := by
  rcases hkn.eq_or_lt with rfl | h
  · simp; have := term_nn j j; have := rate_nn; positivity
  have hn' : n ≤ (j+1)*2^(j+1) := hn.trans (threshold_mono (Nat.le_succ j))
  have hs := right_sum n (j+1) (n-(j+1)) (by omega) hn' (by omega)
  rw [show j+1+(n-(j+1)) = n by omega] at hs
  linarith [right_step hk h hn]

private lemma cutoff_large : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*2^b)] with n hn
  exact Nat.le_findGreatest (P := fun i => i*2^i ≤ n)
    ((Nat.le_mul_of_pos_right b (by positivity)).trans hn) hn

private lemma ratio_bounds (n : ℕ) (ht : 1 ≤ cutoff n) :
    let t := cutoff n
    let ratio := coefficient n / (term n t + term n (t+1))
    1 ≤ ratio ∧ ratio ≤ 1 + 10*rate^t := by
  let t := cutoff n
  change 1 ≤ coefficient n / (term n t + term n (t+1)) ∧
    coefficient n / (term n t + term n (t+1)) ≤ 1 + 10*rate^t
  change 1 ≤ t at ht
  have hn : t*2^t ≤ n := Nat.findGreatest_spec (P := fun i => i*2^i ≤ n)
    (Nat.zero_le n) (by simp)
  have htwo : 2 ≤ 2^t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have htn : t+1 ≤ n := by nlinarith
  have hupper : n ≤ (t+1)*2^(t+1) := by
    by_contra! h
    have hh := Nat.le_findGreatest (P := fun i => i*2^i ≤ n) htn h.le
    change t+1 ≤ t at hh
    omega
  have hpos := term_pos ht (by omega : t ≤ n)
  have hpos' := term_nn n (t+1)
  have den : 0 < term n t + term n (t+1) := by linarith
  have heq : coefficient n = (∑ i ∈ Ico 1 t, term n i) + term n t + term n (t+1) +
      ∑ i ∈ Ico (t+2) (n+1), term n i := by
    rw [coeff_sum, ← Finset.Ico_add_one_right_eq_Icc,
      ← sum_Ico_consecutive (term n) (show 1 ≤ t+2 by omega) (show t+2 ≤ n+1 by omega),
      sum_Ico_succ_top (by omega : 1 ≤ t+1), sum_Ico_succ_top ht]
  have hlo : 0 ≤ ∑ i ∈ Ico 1 t, term n i := sum_nonneg fun i _ => term_nn n i
  have hhi : 0 ≤ ∑ i ∈ Ico (t+2) (n+1), term n i := sum_nonneg fun i _ => term_nn n i
  have hl := left_tail n t hn
  have hr := right_tail (by omega : 1 ≤ t+1) htn hupper
  have hp : rate^(t+1) ≤ rate^t := pow_le_pow_of_le_one rate_nn rate_lt.le (by omega)
  have hr' := mul_le_mul_of_nonneg_right hp hpos'
  constructor
  · rw [le_div_iff₀ den]; linarith
  · rw [div_le_iff₀ den]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_415141.main := by
  have hp : Tendsto (fun n => rate ^ cutoff n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one rate_nn rate_lt).comp cutoff_large
  have hu : Tendsto (fun n => 1+10*rate^cutoff n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hp.const_mul 10)
  have hev := (tendsto_atTop.mp cutoff_large) 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hev] with n hn using (ratio_bounds n hn).1
  · filter_upwards [hev] with n hn using (ratio_bounds n hn).2
