import OMAStatements.S_mo_467403

open OMA.S_mo_467403 Set MeasureTheory

private lemma eval_cons' (p : ℝ × ℝ) (L : ExpSum) (x : ℝ) :
    eval (p :: L) x = p.1 * Real.exp (p.2 * x) + eval L x := by
  simp [eval]

private lemma contEval (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil => exact (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons p L ih =>
    simp only [funext (eval_cons' p L)]
    fun_prop

private lemma evalAppend (L R : ExpSum) (x : ℝ) :
    eval (L ++ R) x = eval L x + eval R x := by simp [eval]

private lemma evalProd (L R : ExpSum) (x : ℝ) :
    eval (mul L R) x = eval L x * eval R x := by
  have row (p : ℝ × ℝ) : eval (R.map fun q => (p.1 * q.1, p.2 + q.2)) x =
      (p.1 * Real.exp (p.2 * x)) * eval R x := by
    induction R with
    | nil => simp [eval]
    | cons q R ih =>
      simp only [List.map_cons, eval_cons', ih, add_mul, Real.exp_add]
      ring
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    change eval (_ ++ mul L R) x = _
    rw [evalAppend, row, ih, eval_cons', add_mul]

private lemma evalScale (c : ℝ) (L : ExpSum) (x : ℝ) :
    eval (scale c L) x = c * eval L x := by
  induction L with
  | nil => simp [scale, eval]
  | cons p L ih =>
    change eval ((_, _) :: scale c L) x = _
    rw [eval_cons', ih, eval_cons']
    ring

private lemma evalPow (L : ExpSum) (x : ℝ) (n : ℕ) :
    eval (powers L n) x = eval L x ^ n := by
  induction n with
  | zero => simp [powers, eval]
  | succ n ih => rw [powers, evalProd, ih, pow_succ]

private lemma evalInt (L : ExpSum) (a b : ℝ) :
    (L.map (integralTerm a b)).sum = ∫ x in a..b, eval L x := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    rcases p with ⟨c,d⟩
    simp only [List.map_cons, List.sum_cons, ih, eval_cons']
    rw [intervalIntegral.integral_add (f := fun x => c * Real.exp (d*x))
      (by apply Continuous.intervalIntegrable; fun_prop) ((contEval L).intervalIntegrable ..)]
    congr 1
    rw [intervalIntegral.integral_const_mul]
    by_cases hd : d = 0
    · simp [integralTerm, hd]
    · simp [integralTerm, hd, intervalIntegral.integral_comp_mul_left Real.exp hd,
        integral_exp, div_eq_inv_mul]

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hn
  have hne := Set.nonempty_Icc.mpr hab
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn hne ((contEval B).pow 2).continuousOn
  let M := eval B z ^ 2 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  let r := fun x => 1 - eval B x ^ 2 / M
  let c := fun x => eval A x * eval B x / M
  have hr : Continuous r := continuous_const.sub (((contEval B).pow 2).div_const M)
  have hc : Continuous c := ((contEval A).mul (contEval B)).div_const M
  have hr0 (x) (hx : x ∈ Icc a b) : 0 ≤ r x := by
    have h : eval B x ^ 2 ≤ eval B z ^ 2 := hmax hx
    exact sub_nonneg.mpr ((div_le_one hM).mpr (by dsimp [M]; linarith))
  have hr1 (x) (hx : x ∈ Icc a b) : r x < 1 := by
    have h := div_pos (sq_pos_of_ne_zero (hn x hx)) hM
    dsimp [r]; linarith
  obtain ⟨y, hy, hry⟩ := isCompact_Icc.exists_isMaxOn hne hr.continuousOn
  obtain ⟨w, hw, hcw⟩ := isCompact_Icc.exists_isMaxOn hne hc.norm.continuousOn
  have hgeo := hasSum_geometric_of_lt_one (hr0 y hy) (hr1 y hy)
  have ht (n) : terms A B M a b n =
      ∫ x in a..b, c x * r x ^ n := by
    unfold terms
    rw [evalInt]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [evalProd, evalPow, eval_cons', evalScale, zero_mul, Real.exp_zero, one_mul]
    dsimp [c,r]
    congr 1 <;> ring
  simp_rw [funext ht, intervalIntegral.integral_of_le hab]
  apply hasSum_integral_of_dominated_convergence (fun n _ => ‖c w‖ * r y ^ n)
  · intro n
    exact (hc.mul (hr.pow n)).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    rw [norm_mul, norm_pow, Real.norm_eq_abs (r x), abs_of_nonneg (hr0 x hx')]
    exact mul_le_mul (hcw hx') (pow_le_pow_left₀ (hr0 x hx') (hry hx') n)
      (pow_nonneg (hr0 x hx') n) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun _ => (hgeo.mul_left ‖c w‖).summable
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    have hg := (hasSum_geometric_of_lt_one (hr0 x hx') (hr1 x hx')).mul_left (c x)
    have he : c x * (1 - r x)⁻¹ = eval A x / eval B x := by
      dsimp [c,r]
      field_simp [hM.ne', hn x hx']
      ring
    rwa [he] at hg

