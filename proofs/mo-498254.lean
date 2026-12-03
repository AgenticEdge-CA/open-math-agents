import OMAStatements.S_mo_498254

open scoped BigOperators Nat Interval
open Finset Filter Set
open OMA.S_mo_498254

namespace MO498254

-- The k-th block samples [k, k + 1] at square roots of k² + 2j.
private noncomputable def node (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  Real.sqrt ((k : ℝ)^2 + 2 * (j.val : ℝ)) - k

private lemma node_sq (k : ℕ) (j : Fin (k + 1)) :
    (node k j + k)^2 = (k : ℝ)^2 + 2 * (j.val : ℝ) := by
  rw [node, sub_add_cancel, Real.sq_sqrt (by positivity)]

private lemma node_nonneg (k : ℕ) (j : Fin (k+1)) : 0 ≤ node k j := by
  unfold node
  apply sub_nonneg.mpr
  calc
    (k : ℝ) = Real.sqrt ((k : ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ j.val by positivity])

private lemma node_le_one (k : ℕ) (j : Fin (k+1)) : node k j ≤ 1 := by
  have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hn := node_nonneg k j
  have hsq := node_sq k j
  by_contra! h
  have hh : 0 < (node k j - 1) * (node k j + 1 + 2 * k) :=
    mul_pos (by linarith) (by positivity)
  nlinarith

private lemma node_separation (k : ℕ) (i j : Fin (k+1)) :
    |(i.val : ℝ) - j.val| ≤ (k + 1 : ℝ) * |node k i - node k j| := by
  have hni := node_nonneg k i
  have hnj := node_nonneg k j
  have hbi := node_le_one k i
  have hbj := node_le_one k j
  have heq : 2 * ((i.val : ℝ) - j.val) =
      (node k i - node k j) * (node k i + node k j + 2*k) := by
    nlinarith [node_sq k i, node_sq k j]
  have habs := congrArg abs heq
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (show 0 ≤ node k i + node k j + 2*k by positivity)] at habs
  have hb := mul_le_mul_of_nonneg_left
    (show node k i + node k j + 2*k ≤ 2 * (k + 1) by linarith)
    (abs_nonneg (node k i - node k j))
  linarith

private lemma node_injective (k : ℕ) : Function.Injective (node k) := by
  intro i j h
  have hi := node_sq k i
  have hj := node_sq k j
  rw [h] at hi
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private def indexDistance (i j : ℕ) : ℕ := if i = j then 1 else i-j + (j-i)

private lemma prod_indexDistance (k i : ℕ) (hi : i ≤ k) :
    ∏ j ∈ range (k+1), indexDistance i j = i ! * (k-i)! := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [indexDistance]
  | succ k ih =>
    rw [prod_range_succ]
    by_cases hi' : i ≤ k
    · rw [ih hi']
      have h₁ : i ≠ k+1 := by omega
      have h₂ : i-(k+1) = 0 := by omega
      have h₃ : k+1-i = (k-i)+1 := by omega
      rw [indexDistance, if_neg h₁, h₂, zero_add, h₃, Nat.factorial_succ]
      ac_rfl
    · have h : i = k+1 := by omega
      subst i
      simp only [indexDistance, ite_true, mul_one, Nat.sub_self, Nat.factorial_zero]
      trans ∏ j ∈ range (k+1), ((k+1)-j)
      · apply prod_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [if_neg (by omega), show j-(k+1) = 0 by omega, add_zero]
      · rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun j => j+1)]
        apply prod_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        omega

private lemma prod_val_dist (k : ℕ) (i : Fin (k+1)) :
    ∏ j ∈ (univ : Finset (Fin (k+1))).erase i, |(i.val : ℝ) - j.val| =
      (i.val ! : ℝ) * ((k-i.val)! : ℝ) := by
  have hfactor (j : Fin (k+1)) (hj : j ≠ i) :
      |(i.val : ℝ) - j.val| = (indexDistance i.val j.val : ℝ) := by
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    rw [indexDistance, if_neg hne, Nat.cast_add]
    by_cases h : j.val ≤ i.val
    · rw [Nat.cast_sub h, show j.val - i.val = 0 by omega, Nat.cast_zero, add_zero,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · have h' : i.val ≤ j.val := by omega
      rw [Nat.cast_sub h', show i.val - j.val = 0 by omega, Nat.cast_zero, zero_add,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h'))]
      ring
  rw [show (∏ j ∈ univ.erase i, |(i.val : ℝ) - (j.val : ℝ)|) =
      ∏ j ∈ univ.erase i, (indexDistance i.val j.val : ℝ) by
    exact prod_congr rfl fun j hj => hfactor j (mem_erase.mp hj).1]
  rw [show (∏ j ∈ univ.erase i, (indexDistance i.val j.val : ℝ)) =
      ∏ j : Fin (k+1), (indexDistance i.val j.val : ℝ) by
    simpa [indexDistance] using
      (prod_erase_mul (s := (univ : Finset (Fin (k+1))))
        (f := fun j => (indexDistance i.val j.val : ℝ)) (mem_univ i))]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => (indexDistance i.val j : ℝ))]
  exact_mod_cast prod_indexDistance k i.val (Nat.le_of_lt_succ i.isLt)

private noncomputable def basisPoly (k : ℕ) (i : Fin (k+1)) : Polynomial ℝ :=
  Lagrange.basis univ (node k) i

private lemma basis_bound (k : ℕ) (i : Fin (k+1)) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(basisPoly k i).eval x| ≤ (2 : ℝ)^k * Real.exp (k+1) := by
  let s : Finset (Fin (k+1)) := univ.erase i
  have hs : s.card = k := by simp [s]
  let D : ℝ := ∏ j ∈ s, |node k i - node k j|
  have hD : 0 < D := by
    apply prod_pos
    intro j hj
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h =>
      (mem_erase.mp hj).1 ((node_injective k h).symm)))
  have hb : |(basisPoly k i).eval x| =
      (∏ j ∈ s, |x - node k j|) / D := by
    simp [basisPoly, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, s, D,
      abs_prod, abs_mul, abs_inv, prod_mul_distrib, prod_inv_distrib, div_eq_inv_mul]
  have hxD : (∏ j ∈ s, |x - node k j|) ≤ 1 := by
    apply prod_le_one
    · exact fun j _ => abs_nonneg _
    · intro j _
      exact abs_le.mpr ⟨by linarith [hx.1, node_le_one k j],
        by linarith [hx.2, node_nonneg k j]⟩
  have hprod : (i.val ! : ℝ) * ((k-i.val)! : ℝ) ≤ (k+1 : ℝ)^k * D := by
    rw [← prod_val_dist k i]
    change (∏ j ∈ s, |(i.val : ℝ) - j.val|) ≤ (k+1 : ℝ)^k * D
    rw [← show (∏ _j ∈ s, (k+1 : ℝ)) = (k+1 : ℝ)^k by rw [prod_const, hs] ]
    rw [show D = ∏ j ∈ s, |node k i - node k j| from rfl, ← prod_mul_distrib]
    exact prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => node_separation k i j)
  have hchoose : (k.choose i.val : ℝ) * ((i.val ! : ℝ) * ((k-i.val)! : ℝ)) = k ! := by
    exact_mod_cast (by
      rw [← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt) :
      k.choose i.val * (i.val ! * (k-i.val)!) = k !)
  have hfact : (0 : ℝ) < (k ! : ℝ) := by positivity
  have hP : (0 : ℝ) < (i.val ! : ℝ) * ((k-i.val)! : ℝ) := by positivity
  rw [hb]
  calc
    _ ≤ 1 / D := div_le_div_of_nonneg_right hxD hD.le
    _ ≤ (k+1 : ℝ)^k / ((i.val ! : ℝ) * ((k-i.val)! : ℝ)) := by
      rw [div_le_div_iff₀ hD hP, one_mul]
      exact hprod
    _ = (k.choose i.val : ℝ) * ((k+1 : ℝ)^k / (k ! : ℝ)) := by
      rw [← hchoose]
      have hc : (k.choose i.val : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
      field_simp
    _ ≤ _ := mul_le_mul
      (by exact_mod_cast Nat.choose_le_two_pow k i.val)
      (Real.pow_div_factorial_le_exp (x := (k : ℝ) + 1) (by positivity) k) (by positivity) (by positivity)

-- Integrating the Lagrange basis gives a quadrature rule exact on low degree polynomials.
private noncomputable def weight (k : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ x in (0 : ℝ)..1, (basisPoly k i).eval x

private lemma weight_bound (k : ℕ) (i : Fin (k+1)) :
    |weight k i| ≤ (2 : ℝ)^k * Real.exp (k+1) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := (2 : ℝ)^k * Real.exp (k+1))
    (f := fun x => (basisPoly k i).eval x) (fun x hx => by
      rw [Real.norm_eq_abs]
      apply basis_bound k i
      simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using uIoc_subset_uIcc hx)
  simpa [weight, Real.norm_eq_abs] using h

private lemma count_bound (k : ℕ) : (k + 1 : ℝ) ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith

private lemma interpolate_power (k m : ℕ) (hm : m < k + 1) (x : ℝ) :
    (∑ i : Fin (k+1), (basisPoly k i).eval x * node k i ^ m) = x ^ m := by
  have hp : (Polynomial.X ^ m : Polynomial ℝ).degree <
      ((univ : Finset (Fin (k+1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]
    exact_mod_cast hm
  have h := congrArg (Polynomial.eval x)
    (Lagrange.eq_interpolate (f := (Polynomial.X ^ m : Polynomial ℝ))
      (node_injective k).injOn hp)
  simpa [Lagrange.interpolate_apply, basisPoly, Polynomial.eval_finsetSum, mul_comm] using h.symm

private noncomputable def taylorExp (k : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ range k, w ^ m / (m ! : ℂ)

private lemma interpolate_taylor (k : ℕ) (w : ℂ) (x : ℝ) :
    (∑ i : Fin (k+1), Complex.ofReal ((basisPoly k i).eval x) *
      taylorExp k (w * (node k i : ℂ))) = taylorExp k (w * (x : ℂ)) := by
  simp only [taylorExp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  simp only [mul_pow]
  simp_rw [show ∀ a b c d : ℂ, a * (b * c / d) = (b / d) * (a * c) by
    intros
    ring]
  rw [← mul_sum]
  have hh := congrArg Complex.ofReal (interpolate_power k m (by
    have := mem_range.mp hm
    omega) x)
  push_cast at hh
  rw [hh]
  ring

private lemma exp_remainder (k : ℕ) (w : ℂ) {R : ℝ} (hR : ‖w‖ ≤ R) :
    ‖Complex.exp w - taylorExp k w‖ ≤ Real.exp R * (R^k / (k ! : ℝ)) := by
  have hr (x : ℝ) : HasSum (fun m : ℕ => x^m / (m ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have ht : HasSum (fun m : ℕ => ‖w‖^(m+k) / ((m+k)! : ℝ))
      (Real.exp ‖w‖ - ∑ m ∈ range k, ‖w‖^m / (m ! : ℝ)) := by
    apply (hasSum_nat_add_iff (f := fun m : ℕ => ‖w‖^m / (m ! : ℝ)) k).mpr
    simpa using hr ‖w‖
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  calc
    _ ≤ _ := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w k
    _ = _ := ht.tsum_eq.symm
    _ ≤ ∑' m : ℕ, (R^k / (k ! : ℝ)) * (R^m / (m ! : ℝ)) := by
      apply Summable.tsum_le_tsum _ ht.summable ((hr R).mul_left _).summable
      intro m
      rw [div_mul_div_comm, ← pow_add, add_comm k m]
      gcongr
      rw [mul_comm]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m k)
    _ = _ := by rw [((hr R).mul_left (R^k / (k ! : ℝ))).tsum_eq, mul_comm]

private noncomputable def unitIntegral (w : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (w * (x : ℂ))

private lemma unitIntegral_formula {w : ℂ} (hw : w ≠ 0) :
    unitIntegral w = (Complex.exp w - 1) / w := by
  simpa [unitIntegral] using (integral_exp_mul_complex (a := 0) (b := 1) hw)

private lemma unitIntegral_differentiable : Differentiable ℂ unitIntegral := by
  have he : unitIntegral = dslope Complex.exp 0 := by
    funext w
    by_cases hw : w = 0
    · subst w
      simp [unitIntegral, dslope_same, (Complex.hasDerivAt_exp 0).deriv]
    · rw [unitIntegral_formula hw, dslope_of_ne _ hw, slope]
      simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [he]
  intro w
  by_cases hw : w = 0
  · subst w
    have hp := (Complex.differentiable_exp.analyticAt 0).hasFPowerSeriesAt
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  · exact (differentiableAt_dslope_of_ne hw).mpr (Complex.differentiable_exp w)

private noncomputable def quad (k : ℕ) (w : ℂ) : ℂ :=
  ∑ i : Fin (k+1), (weight k i : ℂ) * Complex.exp (w * (node k i : ℂ))

private noncomputable def interpolatedExp (k : ℕ) (w : ℂ) (x : ℝ) : ℂ :=
  ∑ i : Fin (k+1), Complex.ofReal ((basisPoly k i).eval x) * Complex.exp (w * (node k i : ℂ))

private lemma quad_integral (k : ℕ) (w : ℂ) :
    quad k w = ∫ x in (0 : ℝ)..1, interpolatedExp k w x := by
  unfold quad interpolatedExp
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_comm _ (Complex.exp _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, weight]
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma exp_mul_real_norm {w : ℂ} {x R : ℝ} (hR : ‖w‖ ≤ R)
    (hx : x ∈ Set.Icc 0 1) : ‖w * (x : ℂ)‖ ≤ R := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx.2).trans hR

private lemma aggregate_bound (k : ℕ) :
    (k + 1 : ℝ) * ((2 : ℝ)^k * Real.exp (k+1)) ≤
      Real.exp 1 * (4 * Real.exp 1)^k := by
  calc
    _ ≤ 2^k * ((2 : ℝ)^k * Real.exp (k+1)) :=
      mul_le_mul_of_nonneg_right (count_bound k) (by positivity)
    _ = _ := by
      have h : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
        simp [← Real.exp_nat_mul]
      rw [Real.exp_add, h, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring

private lemma quad_error (k : ℕ) (w : ℂ) {R : ℝ} (hR : ‖w‖ ≤ R) :
    ‖quad k w - unitIntegral w‖ ≤
      (2 * Real.exp 1 * Real.exp R) * ((4 * Real.exp 1)^k * (R^k / (k ! : ℝ))) := by
  let E : ℝ := Real.exp R * (R^k / (k ! : ℝ))
  let B : ℝ := (2 : ℝ)^k * Real.exp (k+1)
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (x : ℝ) : interpolatedExp k w x - taylorExp k (w * (x : ℂ)) =
      ∑ i : Fin (k+1), Complex.ofReal ((basisPoly k i).eval x) *
        (Complex.exp (w * (node k i : ℂ)) - taylorExp k (w * (node k i : ℂ))) := by
    simp_rw [mul_sub, sum_sub_distrib, interpolate_taylor]
    rfl
  have hb : ‖quad k w - unitIntegral w‖ ≤ (k + 1 : ℝ) * (B * E) + E := by
    rw [quad_integral, unitIntegral, ← intervalIntegral.integral_sub]
    · have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := (k + 1 : ℝ) * (B * E) + E)
        (f := fun x => interpolatedExp k w x - Complex.exp (w * (x : ℂ))) (fun x hx => by
          have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using uIoc_subset_uIcc hx
          calc
            _ ≤ ‖interpolatedExp k w x - taylorExp k (w * (x : ℂ))‖ +
                ‖Complex.exp (w * (x : ℂ)) - taylorExp k (w * (x : ℂ))‖ :=
                by
                  rw [norm_sub_rev (Complex.exp _) (taylorExp _ _)]
                  exact norm_sub_le_norm_sub_add_norm_sub ..
            _ ≤ _ := by
              apply add_le_add _ (exp_remainder k _ (exp_mul_real_norm hR hx'))
              rw [hp]
              refine (norm_sum_le _ _).trans ?_
              trans ∑ _i : Fin (k+1), (B * E)
              · apply sum_le_sum
                intro i _
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (basis_bound k i hx')
                  (exp_remainder k _ (exp_mul_real_norm hR
                    ⟨node_nonneg k i, node_le_one k i⟩)) (norm_nonneg _) hB
              · simp [nsmul_eq_mul, Nat.cast_succ])
      simpa using hh
    · exact Continuous.intervalIntegrable (by unfold interpolatedExp; fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  refine hb.trans ?_
  have hbase : (1 : ℝ) ≤ Real.exp 1 * (4 * Real.exp 1)^k := by
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    exact one_le_mul_of_one_le_of_one_le he (one_le_pow₀ (by linarith))
  have ha := mul_le_mul_of_nonneg_right (aggregate_bound k) hE
  have h₁ := mul_le_mul_of_nonneg_right hbase hE
  dsimp [B] at *
  dsimp only [E] at *
  linarith [show (k + 1 : ℝ) * ((2 : ℝ)^k * Real.exp (k+1) *
    (Real.exp R * (R^k / (k ! : ℝ)))) =
    ((k + 1 : ℝ) * ((2 : ℝ)^k * Real.exp (k+1))) *
      (Real.exp R * (R^k / (k ! : ℝ))) by ring,
    show 2 * (Real.exp 1 * (4 * Real.exp 1)^k * (Real.exp R * (R^k / (k ! : ℝ)))) =
      (2 * Real.exp 1 * Real.exp R) * ((4 * Real.exp 1)^k * (R^k / (k ! : ℝ))) by ring]


-- The quadrature errors decay factorially on bounded sets, even after shifting each block.
private noncomputable def errorTerm (k : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (w * ((k+1 : ℕ) : ℂ)) * (quad (k+1) w - unitIntegral w)

private noncomputable def errorBound (R : ℝ) (k : ℕ) : ℝ :=
  (2 * Real.exp 1 * Real.exp R) *
  ((Real.exp R * (4 * Real.exp 1) * R)^(k+1) / ((k+1)! : ℝ))

private lemma errorTerm_bound (k : ℕ) (w : ℂ) {R : ℝ} (hR : ‖w‖ ≤ R) :
    ‖errorTerm k w‖ ≤ errorBound R k := by
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have he : ‖Complex.exp (w * ((k+1 : ℕ) : ℂ))‖ ≤ (Real.exp R)^(k+1) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    rw [mul_comm w.re]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm w).trans hR) (by positivity)
  rw [errorTerm, norm_mul]
  refine (mul_le_mul he (quad_error (k+1) w hR) (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [errorBound, mul_pow]
  ring

private lemma summable_errorBound (R : ℝ) : Summable (errorBound R) := by
  exact ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_div_factorial (Real.exp R * (4 * Real.exp 1) * R))).mul_left _

private noncomputable def entireError (w : ℂ) : ℂ := ∑' k, errorTerm k w

private lemma errorTerm_differentiable (k : ℕ) : Differentiable ℂ (errorTerm k) := by
  have hq : Differentiable ℂ (quad (k+1)) := by
    unfold quad
    exact Differentiable.fun_sum fun _ _ => by fun_prop
  exact (by fun_prop : Differentiable ℂ
    (fun w : ℂ => Complex.exp (w * ((k+1 : ℕ) : ℂ)))).mul
    (hq.sub unitIntegral_differentiable)

private lemma entireError_differentiable : Differentiable ℂ entireError := by
  intro w
  let R := ‖w‖ + 1
  have hopen : IsOpen {z : ℂ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  have hw : w ∈ {z : ℂ | ‖z‖ < R} := by change ‖w‖ < ‖w‖ + 1; linarith
  have hs := Complex.differentiableOn_tsum_of_summable_norm (F := errorTerm)
    (summable_errorBound R) (fun k => (errorTerm_differentiable k).differentiableOn)
    hopen (fun k z hz => errorTerm_bound k z (show ‖z‖ < R from hz).le)
  exact hs.differentiableAt (hopen.mem_nhds hw)

private abbrev Sample := Σ k : ℕ, Fin (k+1+1)

private def sampleIndex (p : Sample) : ℕ := (p.1+1)^2 + 2*p.2.val - 1

private lemma sampleIndex_succ (p : Sample) :
    sampleIndex p + 1 = (p.1+1)^2 + 2*p.2.val := by
  unfold sampleIndex
  have : 0 < (p.1+1)^2 := by positivity
  omega

private lemma sampleIndex_injective : Function.Injective sampleIndex := by
  rintro ⟨k,i⟩ ⟨l,j⟩ heq
  have he := congrArg (fun n : ℕ => n+1) heq
  simp only [sampleIndex_succ] at he
  change (k+1)^2 + 2*i.val = (l+1)^2 + 2*j.val at he
  have hi : i.val ≤ k+1 := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ l+1 := Nat.le_of_lt_succ j.isLt
  have gap (a b : ℕ) (hab : a < b) : (a+1)^2 + 2*(a+1) < (b+1)^2 := by
    have h : (a+2)^2 ≤ (b+1)^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hkl : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have hg := gap k l h
      omega
    · exact h
    · have hg := gap l k h
      omega
  subst l
  have hij : i = j := Fin.ext (by omega)
  subst j
  rfl

private noncomputable def frequency (p : Sample) : ℝ :=
  ((p.1+1 : ℕ) : ℝ) + node (p.1+1) p.2

private lemma frequency_sqrt (p : Sample) :
    frequency p = Real.sqrt ((sampleIndex p : ℝ) + 1) := by
  unfold frequency node
  rw [add_sub_cancel]
  congr 1
  exact_mod_cast (sampleIndex_succ p).symm

private noncomputable def sampleTerm (w : ℂ) (p : Sample) : ℂ :=
  (weight (p.1+1) p.2 : ℂ) * Complex.exp (w * (frequency p : ℂ))

private lemma sampleTerm_row (w : ℂ) (k : ℕ) :
    (∑ i : Fin (k+1+1), sampleTerm w ⟨k,i⟩) =
      Complex.exp (w * ((k+1 : ℕ) : ℂ)) * quad (k+1) w := by
  rw [quad, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [sampleTerm, frequency, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [mul_add, Complex.exp_add]
  ring

private lemma sampleTerm_summable (w : ℂ) (hw : w.re ≤ -10) :
    Summable (sampleTerm w) := by
  apply summable_norm_iff.mp
  apply (summable_sigma_of_nonneg (fun p : Sample => norm_nonneg (sampleTerm w p))).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp_rw [tsum_fintype]
  have hgeo : Summable (fun k : ℕ => Real.exp 1 * Real.exp (-5)^(k+1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)))).mul_left _
  refine hgeo.of_nonneg_of_le (fun k => sum_nonneg (fun _ _ => norm_nonneg _)) ?_
  intro k
  let m : ℕ := k+1
  have hexp (i : Fin (m+1)) :
      ‖Complex.exp (w * (frequency ⟨k,i⟩ : ℂ))‖ ≤ Real.exp (-10 * (m : ℝ)) := by
    have hn := node_nonneg m i
    have hm : (0 : ℝ) ≤ m := by positivity
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    change w.re * ((m : ℝ) + node m i) ≤ -10 * (m : ℝ)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show w.re ≤ 0 by linarith) hn,
      mul_le_mul_of_nonneg_right hw hm]
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have h5 : 4 * Real.exp 1 ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]
    gcongr
  change (∑ i : Fin (m+1), ‖sampleTerm w ⟨k,i⟩‖) ≤ Real.exp 1 * Real.exp (-5)^m
  calc
    _ ≤ ∑ _i : Fin (m+1), ((2 : ℝ)^m * Real.exp (m+1)) * Real.exp (-10 * (m : ℝ)) := by
      apply sum_le_sum
      intro i _
      change ‖(weight m i : ℂ) * Complex.exp (w * (frequency ⟨k,i⟩ : ℂ))‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (weight_bound m i) (hexp i) (norm_nonneg _) (by positivity)
    _ = ((m + 1 : ℝ) * ((2 : ℝ)^m * Real.exp (m+1))) * Real.exp (-10 * (m : ℝ)) := by
      simp [nsmul_eq_mul, Nat.cast_succ, mul_assoc]
    _ ≤ (Real.exp 1 * (4 * Real.exp 1)^m) * Real.exp (-10 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (aggregate_bound m) (Real.exp_pos _).le
    _ ≤ (Real.exp 1 * Real.exp 5^m) * Real.exp (-10 * (m : ℝ)) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring

-- The integrals over the successive unit intervals sum to the Laplace term with one pole.
private lemma mainPart_hasSum (w : ℂ) (hw : w.re < 0) :
    HasSum (fun k : ℕ => Complex.exp (w * ((k+1 : ℕ) : ℂ)) * unitIntegral w)
      (- Complex.exp w / w) := by
  have hn : ‖Complex.exp w‖ < 1 := by rwa [Complex.norm_exp, Real.exp_lt_one_iff]
  have hne : w ≠ 0 := by
    intro h
    simp [h] at hw
  have he : 1 - Complex.exp w ≠ 0 := by
    intro h
    have heq : Complex.exp w = 1 := (sub_eq_zero.mp h).symm
    simp [heq] at hn
  have hs := (hasSum_geometric_of_norm_lt_one hn).mul_left (Complex.exp w * unitIntegral w)
  have hval : (Complex.exp w * unitIntegral w) * (1 - Complex.exp w)⁻¹ =
      -Complex.exp w / w := by
    rw [unitIntegral_formula hne]
    field_simp
    ring
  rw [hval] at hs
  apply hs.congr_fun
  intro k
  rw [mul_comm w, Complex.exp_nat_mul, pow_succ]
  ring

private lemma sampleTerm_hasSum (w : ℂ) (hw : w.re ≤ -10) :
    HasSum (sampleTerm w) (entireError w - Complex.exp w / w) := by
  have hs := (sampleTerm_summable w hw).hasSum
  have hsrow := hs.sigma (fun k => hasSum_fintype (fun i : Fin (k+1+1) => sampleTerm w ⟨k,i⟩))
  have herror : HasSum (fun k => errorTerm k w) (entireError w) :=
    ((summable_errorBound ‖w‖).of_norm_bounded (fun k => errorTerm_bound k w le_rfl)).hasSum
  have hrow : HasSum (fun k => ∑ i : Fin (k+1+1), sampleTerm w ⟨k,i⟩)
      (entireError w - Complex.exp w / w) := by
    have hc := herror.add (mainPart_hasSum w (by linarith))
    rw [neg_div, ← sub_eq_add_neg] at hc
    refine hc.congr_fun fun k => ?_
    rw [sampleTerm_row, errorTerm]
    ring
  rwa [hsrow.unique hrow] at hs

private noncomputable def pole : ℂ := 1 - 10 * Complex.I

private noncomputable def shifted (z : ℂ) : ℂ := Complex.I * (z - pole)

private noncomputable def coefficients (n : ℕ) : ℂ :=
  Function.extend sampleIndex (sampleTerm (-Complex.I * pole)) 0 (n-1)

private noncomputable def continuation (z : ℂ) : ℂ :=
  entireError (shifted z) - Complex.exp (shifted z) / shifted z

private lemma shifted_re (z : ℂ) : (shifted z).re = -z.im - 10 := by
  simp [shifted, pole, Complex.mul_re, Complex.mul_im, Complex.sub_im]
  ring

private lemma agrees (z : ℂ) (hz : 0 < z.im) :
    HasSum (term 2 coefficients z) (continuation z) := by
  have hshift : (shifted z).re ≤ -10 := by rw [shifted_re]; linarith
  have h := (hasSum_extend_zero sampleIndex_injective).mpr (sampleTerm_hasSum (shifted z) hshift)
  refine h.congr_fun fun n => ?_
  by_cases hn : ∃ p : Sample, sampleIndex p = n
  · obtain ⟨p,rfl⟩ := hn
    unfold term coefficients
    dsimp only
    rw [Nat.add_sub_cancel, sampleIndex_injective.extend_apply,
      sampleIndex_injective.extend_apply]
    norm_num only [Nat.cast_ofNat]
    have hfreq : Real.rpow ((sampleIndex p : ℝ) + 1) (1 / 2) = frequency p := by
      change ((sampleIndex p : ℝ) + 1) ^ (1 / 2 : ℝ) = frequency p
      rw [← Real.sqrt_eq_rpow, ← frequency_sqrt]
    rw [hfreq]
    unfold sampleTerm shifted
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · unfold term coefficients
    dsimp only
    rw [Nat.add_sub_cancel, Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
    simp

private lemma shifted_analytic (z : ℂ) : AnalyticAt ℂ shifted z := by
  exact (show Differentiable ℂ shifted by unfold shifted; fun_prop).analyticAt z

private lemma error_analytic (z : ℂ) : AnalyticAt ℂ (fun u => entireError (shifted u)) z :=
  (entireError_differentiable.analyticAt (shifted z)).comp (shifted_analytic z)

private lemma exp_analytic (z : ℂ) : AnalyticAt ℂ (fun u => Complex.exp (shifted u)) z :=
  (Complex.differentiable_exp.analyticAt (shifted z)).comp (shifted_analytic z)

private lemma continuation_meromorphic : Meromorphic continuation := by
  intro z
  exact (error_analytic z).meromorphicAt.sub
    ((exp_analytic z).meromorphicAt.div (shifted_analytic z).meromorphicAt)

private lemma pole_of_neg {z : ℂ} (hz : meromorphicOrderAt continuation z < 0) : z = pole := by
  by_contra hne
  have hshift : shifted z ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hne)
  exact (not_le_of_gt hz) (((error_analytic z).sub
    ((exp_analytic z).div (shifted_analytic z) hshift)).meromorphicOrderAt_nonneg)

private lemma pole_order : meromorphicOrderAt continuation pole = ((-1 : ℤ) : WithTop ℤ) := by
  let g : ℂ → ℂ := fun z =>
    (z - pole) * entireError (shifted z) - Complex.exp (shifted z) / Complex.I
  apply (meromorphicOrderAt_eq_int_iff (continuation_meromorphic pole)).mpr
  refine ⟨g, ?_, ?_, ?_⟩
  · have h : AnalyticAt ℂ (fun z : ℂ => z - pole) pole :=
      (show Differentiable ℂ (fun z : ℂ => z - pole) by fun_prop).analyticAt pole
    exact (h.mul (error_analytic pole)).sub
      ((exp_analytic pole).div analyticAt_const Complex.I_ne_zero)
  · simp [g, shifted, Complex.I_ne_zero]
  · filter_upwards [self_mem_nhdsWithin (a := pole) (s := {pole}ᶜ)] with z hz
    have h : z - pole ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    simp only [g, continuation, shifted, zpow_neg, zpow_one, smul_eq_mul]
    field_simp [Complex.I_ne_zero, h]

end MO498254

open MO498254 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498254.main) := by
  intro h
  have hp : meromorphicOrderAt continuation pole < 0 := by
    rw [pole_order]
    change ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    exact_mod_cast (show (-1 : ℤ) < 0 by omega)
  have him := h 2 coefficients continuation (by decide) agrees continuation_meromorphic
    (fun z hz => by rw [pole_of_neg hz, pole_order])
    ⟨{pole}, fun z hz => ⟨pole, by simp, by
      intro hzero
      have hre := congrArg Complex.re hzero
      norm_num [pole, Complex.mul_re] at hre, 1, by norm_num, by simp [pole_of_neg hz]⟩⟩
    pole hp
  norm_num [pole, pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re] at him

