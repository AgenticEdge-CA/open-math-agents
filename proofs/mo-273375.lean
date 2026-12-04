import OMAStatements.S_mo_273375

open MeasureTheory Set
open scoped BigOperators

namespace MO273375

private noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Ioc 0 1)

private instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

private lemma ae_unit : ∀ᵐ x ∂unitMeasure, x ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private lemma integrated_binomial (g : ℝ → ℝ) (hg : Measurable g) (w : ℝ)
    (hw : 0 < w) (hw₁ : w ≤ 1) (h : ∀ x ∈ Ioc (0 : ℝ) 1, w ≤ g x ∧ g x ≤ 1) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ j * k.choose j) * (∫ x, g x ^ j ∂unitMeasure))
      (∫ x, (g x)⁻¹ ∂unitMeasure) := by
  have majorant := hasSum_geometric_of_lt_one (r := 1 - w) (by linarith) (by linarith)
  have powers (j : ℕ) : Integrable (fun x ↦ g x ^ j) unitMeasure := by
    apply (integrable_const (1 : ℝ)).mono' (hg.pow_const j).aestronglyMeasurable
    filter_upwards [ae_unit] with x hx
    obtain ⟨hlo, hhi⟩ := h x hx
    have hg₀ : 0 ≤ g x := hw.le.trans hlo
    simpa [Real.norm_of_nonneg (pow_nonneg hg₀ j)] using
      pow_le_pow_left₀ hg₀ hhi j
  have geometric : HasSum (fun k : ℕ ↦ ∫ x, (1 - g x) ^ k ∂unitMeasure)
      (∫ x, (g x)⁻¹ ∂unitMeasure) := by
    apply hasSum_integral_of_dominated_convergence (fun k _ ↦ (1 - w) ^ k)
    · intro k
      exact ((measurable_const.sub hg).pow_const k).aestronglyMeasurable
    · intro k
      filter_upwards [ae_unit] with x hx
      obtain ⟨hlo, hhi⟩ := h x hx
      have h₀ : 0 ≤ 1 - g x := sub_nonneg.mpr hhi
      rw [Real.norm_of_nonneg (pow_nonneg h₀ k)]
      exact pow_le_pow_left₀ h₀ (sub_le_sub_left hlo 1) k
    · exact Filter.Eventually.of_forall fun _ ↦ majorant.summable
    · exact integrable_const _
    · filter_upwards [ae_unit] with x hx
      obtain ⟨hlo, hhi⟩ := h x hx
      have hs := hasSum_geometric_of_lt_one (r := 1 - g x) (by linarith) (by linarith)
      simpa using hs
  have binomial (k : ℕ) (y : ℝ) :
      (1 - y) ^ k = ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * k.choose j) * y ^ j := by
    have hy : -y = (-1 : ℝ) * y := by ring
    rw [sub_eq_add_neg, add_comm, hy, add_pow]
    simp only [one_pow, mul_one, mul_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have terms (k : ℕ) :
      (∫ x, (1 - g x) ^ k ∂unitMeasure) =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ j * k.choose j) * (∫ x, g x ^ j ∂unitMeasure) := by
    simp_rw [binomial k (g _)]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro j _
      exact (powers j).const_mul _
  simpa only [terms] using geometric

private noncomputable def ratio (x : ℝ) : ℝ :=
  (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)

private lemma ratio_measurable : Measurable ratio :=
  (by fun_prop : Measurable fun x : ℝ ↦ Real.pi * x / 2).div
    (by fun_prop : Measurable fun x : ℝ ↦ Real.sin (Real.pi * x / 2))

private lemma ratio_bounds {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    1 ≤ ratio x ∧ ratio x ≤ Real.pi / 2 := by
  let t := Real.pi * x / 2
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos (mul_pos Real.pi_pos hx.1) (by norm_num)
  have ht' : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  change 1 ≤ t / Real.sin t ∧ t / Real.sin t ≤ Real.pi / 2
  constructor
  · simpa using (le_div_iff₀ hs).mpr (by simpa using Real.sin_le ht.le)
  · apply (div_le_iff₀ hs).mpr
    have hl := Real.mul_le_sin ht.le ht'
    calc
      t = Real.pi / 2 * (2 / Real.pi * t) := by field_simp
      _ ≤ Real.pi / 2 * Real.sin t := mul_le_mul_of_nonneg_left hl (by positivity)

private lemma moment (n : ℤ) (j : ℕ) :
    OMA.S_mo_273375.f (n * j) = ∫ x, (ratio x ^ (2 * n)) ^ j ∂unitMeasure := by
  rw [OMA.S_mo_273375.f, intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  funext x
  rw [← zpow_natCast, ← zpow_mul, mul_assoc]
  rfl

private lemma single_moment (n : ℤ) :
    OMA.S_mo_273375.f n = ∫ x, ratio x ^ (2 * n) ∂unitMeasure := by
  simpa using moment n 1

end MO273375

open MO273375 OMA.S_mo_273375 in
theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n
  let w : ℝ := (2 / Real.pi) ^ (2 * n)
  let q (x : ℝ) : ℝ := ratio x ^ (2 * n)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w ≤ 1 := by
    have hs : 2 / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    exact pow_le_one₀ (by positivity) hs
  have hq : Measurable q := ratio_measurable.pow_const _
  have qpos (x : ℝ) : ratio x ^ (2 * (n : ℤ)) = q x := by
    dsimp [q]
    rw [← zpow_natCast]
    push_cast
    rfl
  have qneg (x : ℝ) : ratio x ^ (2 * -(n : ℤ)) = (q x)⁻¹ := by
    rw [show (2 : ℤ) * -(n : ℤ) = -(2 * (n : ℤ)) by ring, zpow_neg, qpos]
  have w_inv : w⁻¹ = (Real.pi / 2) ^ (2 * n) := by
    simp [w, ← inv_pow, inv_div]
  have q_bounds (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : 1 ≤ q x ∧ q x ≤ w⁻¹ := by
    obtain ⟨hlo, hhi⟩ := ratio_bounds hx
    dsimp [q]
    rw [w_inv]
    constructor
    · simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlo (2 * n)
    · exact pow_le_pow_left₀ (by linarith) hhi _
  have hforward (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : w ≤ (q x)⁻¹ ∧ (q x)⁻¹ ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := q_bounds x hx
    have hq₀ : 0 < q x := zero_lt_one.trans_le hlo
    constructor
    · rw [← inv_inv w]
      exact (inv_le_inv₀ (inv_pos.mpr hw) hq₀).mpr hhi
    · simpa using (inv_le_inv₀ hq₀ (zero_lt_one : (0 : ℝ) < 1)).mpr hlo
  have hreverse (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : w ≤ w * q x ∧ w * q x ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := q_bounds x hx
    constructor
    · simpa using mul_le_mul_of_nonneg_left hlo hw.le
    · simpa [hw.ne'] using mul_le_mul_of_nonneg_left hhi hw.le
  change HasSum _ (f (n : ℤ)) ∧ HasSum (fun k : ℕ ↦ w * ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * k.choose j * w ^ j * f ((n : ℤ) * j)) (f (-(n : ℤ)))
  constructor
  · rw [single_moment]
    simpa only [moment, qneg, inv_inv, qpos] using
      integrated_binomial (fun x ↦ (q x)⁻¹) hq.inv w hw hw₁ hforward
  · have reverse := (integrated_binomial (fun x ↦ w * q x)
      (measurable_const.mul hq) w hw hw₁ hreverse).mul_left w
    have hlimit : w * (∫ x, (w * q x)⁻¹ ∂unitMeasure) = f (-(n : ℤ)) := by
      rw [← integral_const_mul, single_moment]
      simp only [qneg, mul_inv_rev]
      congr 1
      funext x
      calc
        w * ((q x)⁻¹ * w⁻¹) = (w * w⁻¹) * (q x)⁻¹ := by ring
        _ = (q x)⁻¹ := by simp [hw.ne']
    rw [hlimit] at reverse
    simpa only [mul_pow, integral_const_mul, moment, qpos, mul_assoc] using reverse
