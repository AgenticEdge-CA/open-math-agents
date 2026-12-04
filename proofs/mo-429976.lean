import OMAStatements.S_mo_429976

open Filter
open scoped Topology
open OMA.S_mo_429976

private noncomputable def coeff (n : ℕ) : ℝ := -1 / (4 - ((n : ℝ)⁻¹)^2)

private lemma coeff_step (n : ℕ) :
    coeff (n+1) = -((n:ℝ)+1)^2 / ((2*n+1)*(2*n+3)) := by
  unfold coeff
  push_cast
  have h : (n:ℝ) + 1 ≠ 0 := by positivity
  have h' : 4 - ((n:ℝ)+1)⁻¹ ^ 2 ≠ 0 := by
    intro hh
    field_simp [h] at hh
    nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
  apply (div_eq_div_iff h' (by positivity)).2
  field_simp [h]
  ring

private noncomputable def den : ℕ → ℝ
  | 0 => 1
  | n+1 => den n * (((n:ℝ)+1)/(2*n+1))

private lemma den_pos (n : ℕ) : 0 < den n := by
  induction n with
  | zero => norm_num [den]
  | succ n ih => rw [den]; positivity

private noncomputable def value (n : ℕ) : ℝ :=
  1 - (∑ k ∈ Finset.range n, 1 / ((k:ℝ)+1)) / 4

private lemma value_succ (n : ℕ) :
    value (n+1) = value n - 1 / (4*((n:ℝ)+1)) := by
  simp only [value, Finset.sum_range_succ]
  field_simp
  ring

private lemma pair_eq (n : ℕ) :
    convergentPair coeff n = (den n * value n, den n) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [convergentPair, den, value]
  | one => norm_num [convergentPair, den, value, coeff, Finset.sum_range_succ]
  | more n ih ih' =>
    rw [convergentPair, ih', ih]
    simp only [coeff_step, den, value_succ, Nat.cast_succ,
      Prod.mk.injEq]
    constructor <;> field_simp <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro h
  have hn (n : ℕ) : coeff n ≠ 0 := by
    cases n with
    | zero => norm_num [coeff]
    | succ n => rw [coeff_step]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have hd (n : ℕ) : (convergentPair coeff n).2 ≠ 0 := by
    rw [pair_eq]; exact (den_pos n).ne'
  have ha : AnalyticAt ℝ (fun x : ℝ => -1 / (4-x^2)) 0 := by
    apply AnalyticAt.div analyticAt_const
    · fun_prop
    · norm_num
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun x : ℝ => -x / (16*(4-x^2))) (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt (fun x : ℝ => -x / (16*(4-x^2))) 0 := by fun_prop (disch := norm_num)
    simpa using hh.tendsto
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^3 * (coeff n + 1/4 + 1/(16*(n:ℝ)^2)))
      atTop (𝓝 0) := by
    apply (hc.comp hi).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn'
    change -(n:ℝ)⁻¹ / (16*(4-((n:ℝ)⁻¹)^2)) = _
    have hpos : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hne : (n:ℝ) ≠ 0 := by linarith
    have hden : 4-((n:ℝ)⁻¹)^2 ≠ 0 := by
      intro he
      field_simp [hne] at he
      nlinarith [sq_nonneg ((n:ℝ)-1)]
    have alg (x y : ℝ) (hx : x ≠ 0) (hy : 4-y^2 ≠ 0) (hxy : x*y=1) :
        -y / (16*(4-y^2)) = x^3 * (-1/(4-y^2)+1/4+1/(16*x^2)) := by
      field_simp [hx, hy]
      grobner
    exact alg _ _ hne hden (mul_inv_cancel₀ hne)
  obtain ⟨L,hL⟩ := h coeff hn hd ⟨_,ha,fun _ => rfl⟩ ⟨0,ht⟩
  have hv : Tendsto value atTop (𝓝 L) := by
    apply hL.congr
    intro n
    simp [pair_eq, (den_pos n).ne']
  have hs := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, h₁,h₂⟩ := ((hv.eventually (lt_mem_nhds (show L-1 < L by linarith))).and
    (hs.eventually_gt_atTop (4*(2-L)))).exists
  unfold value at h₁
  change 4*(2-L) < ∑ k ∈ Finset.range n, 1 / ((k:ℝ)+1) at h₂
  linarith
