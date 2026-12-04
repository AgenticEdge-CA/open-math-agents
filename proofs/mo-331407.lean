import OMAStatements.S_mo_331407

open OMA.S_mo_331407

private lemma scale_deriv (g : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => g (t * x)) = fun x => t ^ k * iteratedDeriv k g (t * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp [pow_succ, mul_assoc]

private lemma poly_val (n k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ => (1-x)^n) u = pTerm n k u := by
  rw [iteratedDeriv_comp_const_sub k (fun x : ℝ => x^n)]
  simp [pTerm, mul_assoc]

private lemma log_val (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ => Real.log (1-x)) u = logTerm k u := by
  rw [iteratedDeriv_comp_const_sub]
  cases k with
  | zero => simp [logTerm]
  | succ k =>
    rw [iteratedDeriv_succ', show deriv Real.log = Inv.inv from funext Real.deriv_log,
      iteratedDeriv_eq_iterate, iter_deriv_inv' k]
    rfl

private lemma den_val (n k : ℕ) (t u : ℝ) :
    iteratedDeriv k (fun x : ℝ => (1-x*t)^(-(n+1 : ℤ))) u = denTerm n k t u := by
  simp only [mul_comm _ t]
  rw [scale_deriv (fun y : ℝ => (1-y)^(-(n+1 : ℤ)))]
  rw [iteratedDeriv_comp_const_sub k (fun y : ℝ => y^(-(n+1 : ℤ)))]
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow' _ k]
  simp only [denTerm, mul_comm u t, smul_eq_mul, Int.cast_neg]

theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u _ ht ht1 hu hu1
  have h₁ : 1 - u ≠ 0 := by linarith
  have h₂ : 1 - u*t ≠ 0 := by nlinarith [mul_pos hu (sub_pos.mpr ht1)]
  let P := fun x : ℝ => (1-x)^n
  let L := fun x : ℝ => Real.log (1-x)
  let D := fun x : ℝ => (1-x*t)^(-(n+1 : ℤ))
  have hp (i : ℕ) : ContDiffAt ℝ i P u := by dsimp [P]; fun_prop
  have hl (i : ℕ) : ContDiffAt ℝ i L u := by dsimp [L]; fun_prop (disch := assumption)
  have hD : D = fun x : ℝ => ((1-x*t)^(n+1))⁻¹ := by
    funext x
    change (1-x*t)^(-((n+1 : ℕ) : ℤ)) = _
    rw [zpow_neg, zpow_natCast]
  have hd : ContDiffAt ℝ n D u := by rw [hD]; fun_prop (disch := exact pow_ne_zero _ h₂)
  have hf : f n t = (P * L) * D := by
    funext x
    rw [hD]
    rfl
  have hpl : ContDiffAt ℝ n (P * L) u := (hp n).mul (hl n)
  rw [hf, iteratedDeriv_mul hpl hd]
  simp only [fun i => iteratedDeriv_mul (hp i) (hl i), P, L, D, poly_val, log_val, den_val]
  simp only [Finset.mul_sum, Finset.sum_mul, bound]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    Finset.abs_sum_le_sum_abs _ _)
