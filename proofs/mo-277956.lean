import OMAStatements.S_mo_277956

open MeasureTheory Set Filter Real OMA.S_mo_277956
open scoped Topology

private theorem tail_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => exp (-t) / t) (Ioi x) := by
  apply ((integrableOn_exp_neg_Ioi x).div_const x).mono'
  · exact (by fun_prop : Measurable (fun t : ℝ => exp (-t) / t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) (hx.trans hxt))]
    exact div_le_div_of_nonneg_left (exp_pos _).le hx hxt.le

private theorem tail_lt {x : ℝ} (hx : 0 < x) : E1 x < exp (-x) / x := by
  let d := fun t : ℝ => exp (-t) / x - exp (-t) / t
  have hd {t : ℝ} (ht : x < t) : 0 < d t :=
    sub_pos.mpr (div_lt_div_of_pos_left (exp_pos _) hx ht)
  have hi : IntegrableOn d (Ioi x) :=
    ((integrableOn_exp_neg_Ioi x).div_const x).sub (tail_integrable hx)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi x)] d := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hd ht).le
  have hs : Function.support d ∩ Ioi x = Ioi x :=
    inter_eq_right.mpr fun t ht => (hd ht).ne'
  have hp : 0 < ∫ t in Ioi x, d t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi, hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  dsimp only [d] at hp
  rw [integral_sub ((integrableOn_exp_neg_Ioi x).div_const x) (tail_integrable hx),
    integral_div, integral_exp_neg_Ioi] at hp
  exact sub_pos.mp hp

private theorem tail_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt E1 (-(exp (-x) / x)) x := by
  let f := fun t : ℝ => exp (-t) / t
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hc : ContinuousAt f x :=
    (continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hx.ne'
  have h := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (a := x) (f := f)) hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  apply (h.const_sub (E1 x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  have he := intervalIntegral.integral_interval_add_Ioi (tail_integrable hx) (tail_integrable hy)
  change (∫ t in x..y, f t) + E1 y = E1 x at he
  linarith

private theorem scaled_decreases :
    StrictAntiOn (fun x => exp x * E1 x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => exp t * E1 t)
      (exp x * E1 x + exp x * -(exp (-x) / x)) x := (hasDerivAt_exp x).mul (tail_deriv hx)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [(hd x hx).deriv]
    have h := mul_lt_mul_of_pos_left (tail_lt hx) (exp_pos x)
    linarith

private theorem product_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * E1 t) (E1 x - exp (-x)) x := by
  rw [show E1 x - exp (-x) = 1 * E1 x + x * -(exp (-x) / x) by
    field_simp [hx.ne']
    ring]
  exact (hasDerivAt_id x).mul (tail_deriv hx)

private theorem scaled_exp (x : ℝ) : exp x * exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, exp_zero]

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  constructor
  · intro a ha hroot
    have hone : exp a * E1 a = 1 := hroot ▸ scaled_exp a
    have hmax : IsMaxOn (fun t => t * E1 t) (Ioi 0) a := by
      apply isMaxOn_Ioi_of_deriv (product_deriv ha).continuousAt
      · exact fun t ht => (product_deriv ht.1).differentiableAt.differentiableWithinAt
      · exact fun t ht => (product_deriv (ha.trans ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(product_deriv ht.1).deriv, sub_nonneg]
        apply le_of_mul_le_mul_left _ (exp_pos t)
        rw [scaled_exp, ← hone]
        exact (scaled_decreases ht.1 ha ht.2).le
      · intro t ht
        have hpos := ha.trans ht
        rw [(product_deriv hpos).deriv, sub_nonpos]
        apply le_of_mul_le_mul_left _ (exp_pos t)
        rw [scaled_exp, ← hone]
        exact (scaled_decreases ha hpos ht).le
    exact fun x hx => hmax hx
  · intro a b ha hb h₁ h₂
    apply scaled_decreases.injOn ha hb
    change exp a * E1 a = exp b * E1 b
    rw [h₁, h₂, scaled_exp, scaled_exp]
