import OMAStatements.S_mo_307820

open Polynomial OMA.S_mo_307820
open scoped BigOperators

private theorem objective_eval (P : ℂ[X]) (z : ℂ) :
    objective P z = ((weightedPolynomial P).eval z).re := by
  unfold objective weightedPolynomial
  rw [eval_multisetSum, Multiset.map_map]
  congr 1
  congr 1
  apply congrArg (fun f : ℂ → ℂ => (rootMultiset P).map f)
  funext w
  simp only [Function.comp_def, eval_mul, eval_C, eval_comp, eval_X, div_eq_mul_inv]
  rw [mul_comm w z]
  ac_rfl

private theorem reflected_eval (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (p.sum fun k c => monomial (p.natDegree - k) (star c)).eval z =
      z ^ p.natDegree * star (p.eval z) := by
  have hunit : z * star z = 1 := by
    simpa [hz] using Complex.mul_conj' z
  rw [show p.eval z = p.sum (fun k c => c * z ^ k) from eval_eq_sum]
  simp only [Polynomial.sum_def, eval_finsetSum, eval_monomial, star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkdeg : k ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
  have hpow : z ^ p.natDegree * (star z) ^ k = z ^ (p.natDegree - k) := by
    calc
      z ^ p.natDegree * (star z) ^ k =
          z ^ (p.natDegree - k) * (z ^ k * (star z) ^ k) := by
            conv_lhs => rw [← Nat.sub_add_cancel hkdeg, pow_add]
            rw [mul_assoc]
      _ = _ := by rw [← mul_pow, hunit, one_pow, mul_one]
  rw [star_mul, star_pow, ← hpow]
  ac_rfl

private theorem critical_iff (Q : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).IsRoot z ↔ (z * Q.derivative.eval z).im = 0 := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  rw [IsRoot.def]
  simp only [criticalPolynomial, eval_sub, eval_mul, eval_pow, eval_X, reflected_eval _ hz,
    ← mul_sub, mul_eq_zero, pow_ne_zero _ hz0, false_or, sub_eq_zero]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    change (z * Q.derivative.eval z).im = -(z * Q.derivative.eval z).im at hi
    linarith
  · intro h
    apply Complex.ext
    · exact (Complex.conj_re _).symm
    · change (z * Q.derivative.eval z).im = -(z * Q.derivative.eval z).im
      rw [h, neg_zero]

private noncomputable def onCircle (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem circle_norm (t : ℝ) : ‖onCircle t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem circle_arg {z : ℂ} (hz : ‖z‖ = 1) : onCircle z.arg = z := by
  simpa [onCircle, hz] using Complex.norm_mul_exp_arg_mul_I z

private theorem circle_zero : onCircle 0 = 1 := by
  simp [onCircle]

private theorem eval_circle_deriv (Q : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s => (Q.eval (onCircle s)).re)
      (-(onCircle t * Q.derivative.eval (onCircle t)).im) t := by
  have hi := (hasDerivAt_id (t : ℂ)).mul_const Complex.I
  have he := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp (t : ℂ) hi
  have hq := (Q.hasDerivAt (onCircle t)).comp (t : ℂ) he
  convert hq.real_of_complex using 1 <;> try rfl
  simp only [one_mul]
  change -(onCircle t * Q.derivative.eval (onCircle t)).im =
    (Q.derivative.eval (onCircle t) * (onCircle t * Complex.I)).re
  rw [show Q.derivative.eval (onCircle t) * (onCircle t * Complex.I) =
    (onCircle t * Q.derivative.eval (onCircle t)) * Complex.I by ac_rfl]
  simp [Complex.mul_re]

private theorem candidate_norm (Q : ℂ[X]) {z : ℂ} (h : z ∈ candidates Q) :
    ‖z‖ = 1 := by
  classical
  by_cases hq : criticalPolynomial Q = 0
  · have hz : z = 1 := by simpa [candidates, hq] using h
    simp [hz]
  · rw [candidates, if_neg hq] at h
    exact (Finset.mem_filter.mp h).2

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := by
  classical
  intro P _ _
  let Q := weightedPolynomial P
  let S : Set ℂ := {z | ‖z‖ = 1}
  have hS : IsCompact S := by
    simpa [S, Metric.sphere, dist_zero_right] using
      (isCompact_sphere (0 : ℂ) 1)
  have h1 : (1 : ℂ) ∈ S := by simp [S]
  have hc : Continuous (objective P) := by
    simp only [funext (objective_eval P)]
    exact Complex.continuous_re.comp Q.continuous
  suffices h : ∃ z ∈ candidates Q, z ∈ S ∧ ∀ w ∈ S, objective P z ≤ objective P w by
    obtain ⟨z, hzc, hz, hmin⟩ := h
    refine ⟨z, hzc, ⟨⟨z, hz, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hmin w hw
    · exact fun w hw => hmin w (candidate_norm Q hw)
  by_cases hq : criticalPolynomial Q = 0
  · refine ⟨1, by simp [candidates, hq], h1, ?_⟩
    intro w hw
    have hder (t : ℝ) : HasDerivAt (fun s => (Q.eval (onCircle s)).re) 0 t := by
      have hr : (criticalPolynomial Q).IsRoot (onCircle t) := by simp [hq, IsRoot.def]
      have hi := (critical_iff Q (circle_norm t)).mp hr
      simpa [hi] using eval_circle_deriv Q t
    have he := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
      (fun t => (hder t).deriv) 0 w.arg
    simpa only [circle_zero, circle_arg hw, objective_eval] using he.le
  · obtain ⟨z, hz, hm⟩ := hS.exists_isMinOn ⟨1, h1⟩ hc.continuousOn
    refine ⟨z, ?_, hz, fun w hw => hm hw⟩
    change ‖z‖ = 1 at hz
    have hmin : IsLocalMin (fun s => (Q.eval (onCircle s)).re) z.arg := by
      apply Filter.Eventually.of_forall
      intro t
      have hle : objective P z ≤ objective P (onCircle t) :=
        hm (show onCircle t ∈ S from circle_norm t)
      rw [objective_eval, objective_eval] at hle
      simpa only [circle_arg hz] using hle
    have hder := hmin.hasDerivAt_eq_zero (eval_circle_deriv Q z.arg)
    have hr : (criticalPolynomial Q).IsRoot z := (critical_iff Q hz).mpr (by
      simpa only [circle_arg hz, neg_eq_zero] using hder)
    simpa only [candidates, if_neg hq, Finset.mem_filter, Multiset.mem_toFinset] using
      And.intro ((mem_roots hq).mpr hr) hz
