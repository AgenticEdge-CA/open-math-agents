import OMAStatements.S_arxiv_2302_12644

open OMA.S_arxiv_2302_12644
open scoped BigOperators

private theorem sumFive (f : Fin (4 + 1) → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem convFive (x : Fin 5 → ℝ) :
    autoconvolution (n := 4) x 0 = x 0 * x 0 ∧
    autoconvolution (n := 4) x 1 = 2 * x 0 * x 1 ∧
    autoconvolution (n := 4) x 2 = x 1 * x 1 + 2 * x 0 * x 2 ∧
    autoconvolution (n := 4) x 3 = 2 * x 0 * x 3 + 2 * x 1 * x 2 ∧
    autoconvolution (n := 4) x 4 = x 2 * x 2 + 2 * x 0 * x 4 + 2 * x 1 * x 3 := by
  unfold autoconvolution
  simp only [sumFive]
  norm_num [Fin.le_def, Fin.ext_iff, Fin.val_natCast,
    show (2 : Fin 5) - 1 = 1 by decide,
    show (3 : Fin 5) - 1 = 2 by decide,
    show (3 : Fin 5) - 2 = 1 by decide,
    show (4 : Fin 5) - 1 = 3 by decide,
    show (4 : Fin 5) - 2 = 2 by decide,
    show (4 : Fin 5) - 3 = 1 by decide]
  repeat' (first | apply And.intro | exact True.intro)
  all_goals ring

private def sample (t : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then t else if i = 2 then 1 - t else 0

private def signal (a b c : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else 0

private noncomputable def score (t a q : ℝ) : ℝ :=
  t * Real.log (a * a) + (1 - t) * Real.log q

private noncomputable def firstValue (t : ℝ) : ℝ :=
  2 * (t * Real.log t) + 2 * ((1 - t) * Real.log (1 - t))

private noncomputable def secondValue (t : ℝ) : ℝ :=
  (1 + t) * Real.log ((1 + t) / 2) + (1 - t) * Real.log (1 - t)

-- The two boundary signals exchange which one has the larger score.
private theorem equalValues : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ firstValue t = secondValue t := by
  let gap : ℝ → ℝ := fun t => firstValue t - secondValue t
  have hc₀ : Continuous fun t : ℝ => (1 - t) * Real.log (1 - t) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hc₁ : ContinuousOn (fun t : ℝ => Real.log ((1 + t) / 2)) (Set.Icc 0 (1 / 2)) := by
    apply Real.continuousOn_log.comp (by fun_prop)
    intro x hx
    have hx' := hx.1
    change (1 + x) / 2 ≠ 0
    linarith
  have hc : ContinuousOn gap (Set.Icc 0 (1 / 2)) :=
    ((continuous_const.mul Real.continuous_mul_log).add
      (continuous_const.mul hc₀)).continuousOn.sub
        (((continuous_const.add continuous_id).continuousOn.mul hc₁).add hc₀.continuousOn)
  have hzero : 0 < gap 0 := by
    have hlog : Real.log (1 / 2 : ℝ) < Real.log 1 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    norm_num [gap, firstValue, secondValue] at hlog ⊢
    linarith
  have hhalf : gap (1 / 2) < 0 := by
    have hlog : Real.log (1 / 2 : ℝ) < Real.log (3 / 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    norm_num [gap, firstValue, secondValue, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num]
    linarith
  obtain ⟨t, ht, hgap⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
    (show (0 : ℝ) ∈ Set.Icc (gap (1 / 2)) (gap 0) from ⟨hhalf.le, hzero.le⟩)
  have htpos : 0 < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hgap
      linarith
  exact ⟨t, htpos, ht.2, sub_eq_zero.mp hgap⟩

private theorem logTangent {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    p * Real.log x ≤ p * Real.log p + (x - p) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hp)) hp.le
  rw [Real.log_div hx.ne' hp.ne'] at h
  have he : p * (x / p - 1) = x - p := by
    field_simp
  rw [he] at h
  linarith

private theorem scoreFirst {t a s : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 < a) (hs : 0 < s) :
    score t a (s * s) ≤ firstValue t + 2 * (a + s - 1) := by
  have h₁ := logTangent ht ha
  have h₂ := logTangent (sub_pos.mpr ht') hs
  unfold score firstValue
  rw [Real.log_mul ha.ne' ha.ne', Real.log_mul hs.ne' hs.ne']
  linarith

private theorem scoreSecond {t a s : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 < a) (hs : 0 < s) :
    score t a (2 * a * s) ≤ secondValue t + 2 * (a + s - 1) := by
  have hu : 0 < (1 + t) / 2 := by linarith
  have hv : 0 < (1 - t) / 2 := by linarith
  have h₁ := logTangent hu ha
  have h₂ := logTangent hv hs
  have hlog : Real.log (1 - t) = Real.log 2 + Real.log ((1 - t) / 2) := by
    conv_lhs => rw [show 1 - t = 2 * ((1 - t) / 2) by ring]
    exact Real.log_mul (by norm_num) hv.ne'
  unfold score secondValue
  rw [Real.log_mul ha.ne' ha.ne', Real.log_mul (mul_pos (by norm_num) ha).ne' hs.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne', hlog]
  linarith

private theorem sampleNonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (i : Fin 5) :
    0 ≤ sample t i := by
  unfold sample
  split
  · exact ht
  · split
    · linarith
    · rfl

private theorem signalAdmissible {t a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : 0 < b * b + 2 * a * c) :
    admissible (n := 4) (sample t) (signal a b c) := by
  obtain ⟨h₀, _, h₂, _, _⟩ := convFive (signal a b c)
  constructor
  · intro i
    unfold signal
    split
    · exact ha.le
    · split
      · exact hb
      · split
        · exact hc
        · rfl
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      rw [h₀]
      simpa [signal] using mul_pos ha ha
    by_cases h2 : i = 2
    · subst i
      rw [h₂]
      simpa [signal] using hq
    simp [sample, h0, h2] at hi

private theorem divergenceFive {t : ℝ} {x : Fin 5 → ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : admissible (n := 4) (sample t) x) :
    divergence (n := 4) (sample t) x =
      t * Real.log t + (1 - t) * Real.log (1 - t) - 1
        - score t (x 0) (x 1 * x 1 + 2 * x 0 * x 2)
        + (x 0 + x 1 + x 2)^2 + 2 * (x 0 + x 1) * x 3 + 2 * x 0 * x 4 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := convFive x
  have hq₀ : 0 < x 0 * x 0 := h₀ ▸ hx.2 0 (by simpa [sample] using ht)
  have hq₂ : 0 < x 1 * x 1 + 2 * x 0 * x 2 :=
    h₂ ▸ hx.2 2 (by simpa [sample] using sub_pos.mpr ht')
  unfold divergence score
  rw [sumFive, h₀, h₁, h₂, h₃, h₄]
  norm_num [sample, Fin.ext_iff, Fin.val_natCast, Real.log_div ht.ne' hq₀.ne', Real.log_div (sub_pos.mpr ht').ne' hq₂.ne']
  ring

private theorem scoreBound {t a b c : ℝ} (ht : 0 < t) (ht' : t < 1)
    (heq : firstValue t = secondValue t) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : 0 < b * b + 2 * a * c) :
    score t a (b * b + 2 * a * c) ≤ firstValue t + 2 * (a + (b + c) - 1) := by
  have hs : 0 < b + c := by
    by_contra! h
    have h₁ : b = 0 := by linarith
    have h₂ : c = 0 := by linarith
    simp [h₁, h₂] at hq
  have compare {q : ℝ} (hle : b * b + 2 * a * c ≤ q) :
      score t a (b * b + 2 * a * c) ≤ score t a q := by
    unfold score
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.log_le_log hq hle)
        (sub_pos.mpr ht').le)
  -- For a fixed b + c, one endpoint gives at least as much convolution at index 2.
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  by_cases h : 2 * a ≤ b + c
  · have hm := mul_le_mul_of_nonneg_right h hc
    exact (compare (show b * b + 2 * a * c ≤ (b + c) * (b + c) by nlinarith))
      |>.trans (scoreFirst ht ht' ha hs)
  · have hm := mul_le_mul_of_nonneg_right (le_of_not_ge h) hb
    rw [heq]
    exact (compare (show b * b + 2 * a * c ≤ 2 * a * (b + c) by nlinarith))
      |>.trans (scoreSecond ht ht' ha hs)

private theorem divergenceBound {t : ℝ} {x : Fin 5 → ℝ} (ht : 0 < t) (ht' : t < 1)
    (heq : firstValue t = secondValue t) (hx : admissible (n := 4) (sample t) x) :
    t * Real.log t + (1 - t) * Real.log (1 - t) - firstValue t ≤
      divergence (n := 4) (sample t) x := by
  obtain ⟨h₀, _, h₂, _, _⟩ := convFive x
  have hq₀ : 0 < x 0 * x 0 := h₀ ▸ hx.2 0 (by simpa [sample] using ht)
  have ha : 0 < x 0 := lt_of_le_of_ne (hx.1 0) (by
    intro h
    simp [← h] at hq₀)
  have hq₂ : 0 < x 1 * x 1 + 2 * x 0 * x 2 :=
    h₂ ▸ hx.2 2 (by simpa [sample] using sub_pos.mpr ht')
  have hscore := scoreBound ht ht' heq ha (hx.1 1) (hx.1 2) hq₂
  rw [divergenceFive ht ht' hx]
  have hd : 0 ≤ 2 * (x 0 + x 1) * x 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hx.1 0) (hx.1 1))) (hx.1 3)
  have he : 0 ≤ 2 * x 0 * x 4 := mul_nonneg (mul_nonneg (by norm_num) (hx.1 0)) (hx.1 4)
  nlinarith [sq_nonneg (x 0 + x 1 + x 2 - 1)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_12644.main) := by
  intro unique
  obtain ⟨t, ht, hhalf, heq⟩ := equalValues
  have ht' : t < 1 := by linarith
  let u := (1 + t) / 2
  let v := (1 - t) / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hw : 0 < 1 - t := sub_pos.mpr ht'
  have hab : admissible (n := 4) (sample t) (signal t (1 - t) 0) :=
    signalAdmissible ht hw.le le_rfl (by simpa using mul_pos hw hw)
  have hac : admissible (n := 4) (sample t) (signal u 0 v) :=
    signalAdmissible hu le_rfl hv.le (by simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hu) hv)
  have hmin₁ : signal t (1 - t) 0 ∈ minimizers (n := 4) (sample t) := by
    refine ⟨hab, fun x hx => ?_⟩
    have h := divergenceBound ht ht' heq hx
    rw [divergenceFive ht ht' hab]
    norm_num [signal, Fin.ext_iff, Fin.val_natCast, score, firstValue, Real.log_mul ht.ne' ht.ne', Real.log_mul hw.ne' hw.ne'] at h ⊢
    nlinarith
  have hmin₂ : signal u 0 v ∈ minimizers (n := 4) (sample t) := by
    refine ⟨hac, fun x hx => ?_⟩
    have h := divergenceBound ht ht' heq hx
    rw [heq] at h
    rw [divergenceFive ht ht' hac]
    have huv : u + v = 1 := by dsimp [u, v]; ring
    have hv' : 2 * v = 1 - t := by dsimp [v]; ring
    have hprod : 2 * u * v = u * (1 - t) := by rw [← hv']; ring
    norm_num [signal, Fin.ext_iff, Fin.val_natCast, score]
    rw [huv, hprod, Real.log_mul hu.ne' hu.ne', Real.log_mul hu.ne' hw.ne']
    unfold secondValue at h
    change t * Real.log t + (1 - t) * Real.log (1 - t) -
      ((1 + t) * Real.log u + (1 - t) * Real.log (1 - t)) ≤ _ at h
    linarith
  have he := unique 4 (sample t) (sampleNonneg ht.le ht'.le) (by simpa [sample] using ht) hmin₁ hmin₂
  have hcoord := congrFun he 1
  have : 1 - t = 0 := by simpa [signal] using hcoord
  linarith
