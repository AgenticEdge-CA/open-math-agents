import OMAStatements.S_mo_338042

open Filter MeasureTheory intervalIntegral
open scoped Topology

private lemma periodic_deriv {φ : ℝ → ℂ} {T : ℝ} (hφ : Function.Periodic φ T) :
    Function.Periodic (deriv φ) T := by
  intro x
  have heq : (fun y => φ (y + T)) = φ := funext hφ
  calc
    deriv φ (x + T) = deriv (fun y => φ (y + T)) x := (deriv_comp_add_const φ T x).symm
    _ = deriv φ x := by rw [heq]

private lemma norm_fourier_coe (n : ℤ) (x : ℝ) {T : ℝ} :
    ‖(fourier (T := T) n) (x : AddCircle T)‖ = 1 := by
  rw [fourier_coe_apply]
  have hmul : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑T : ℂ) =
      ↑(2 * Real.pi * (n : ℝ) * x / T) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

private lemma fourier_coe_shift (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    (fourier (T := 2 * Real.pi) (-(n : ℤ))) ((x + Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      -(fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have harg : (2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑(x + Real.pi / (n : ℝ)) / ↑(2 * Real.pi) : ℂ) =
      (2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑(2 * Real.pi)) - Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

private lemma coeff_eq_integral_2pi (φ : ℝ → ℂ) (n : ℤ) :
    OMA.S_mo_338042.coeff φ n =
      (1 / (2 * Real.pi)) • ∫ x in (0 : ℝ)..2 * Real.pi,
        (fourier (T := 2 * Real.pi) (-n)) (x : AddCircle (2 * Real.pi)) * φ x := by
  unfold OMA.S_mo_338042.coeff
  rw [fourierCoeffOn_eq_integral]
  simp [sub_zero, smul_eq_mul]

private lemma mul_coeff_deriv {φ : ℝ → ℂ} (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ)) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * ‖OMA.S_mo_338042.coeff φ n‖ = ‖OMA.S_mo_338042.coeff (deriv φ) n‖ := by
  have h1 := fourierCoeffOn_of_hasDerivAt (by positivity : (0 : ℝ) < 2 * Real.pi)
    (f := φ) (f' := deriv φ) (n := (n : ℤ)) (by exact_mod_cast hn)
    (fun x _ => (hd x).hasDerivAt) (hc.intervalIntegrable 0 (2 * Real.pi))
  have hper0 : φ (2 * Real.pi) - φ 0 = 0 := by
    have := hφ_per 0
    rw [zero_add] at this
    exact sub_eq_zero.mpr this
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hcoeff : OMA.S_mo_338042.coeff φ n =
      (1 / (Complex.I * (n : ℂ))) * OMA.S_mo_338042.coeff (deriv φ) n := by
    unfold OMA.S_mo_338042.coeff
    rw [h1, hper0]
    simp only [Int.cast_natCast, mul_zero, zero_sub]
    push_cast
    field_simp [hpi, hnC, Complex.I_ne_zero]
    ring
  rw [hcoeff, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_I, Complex.norm_natCast, one_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

private lemma tendsto_coeff_zero_of_continuous {φ : ℝ → ℂ}
    (hφ_per : Function.Periodic φ (2 * Real.pi)) (hφ_cont : Continuous φ) :
    Tendsto (fun n : ℕ => ‖OMA.S_mo_338042.coeff φ n‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn φ (Set.Icc (-1 : ℝ) (2 * Real.pi + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨r, hr_pos, hr⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / min 1 r)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn_ne
  have hN_lt : Real.pi / min 1 r < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  set δ : ℝ := Real.pi / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hn_pos
  have hmin_pos : 0 < min 1 r := lt_min one_pos hr_pos
  have hδ_lt_min : δ < min 1 r := by
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hmin_pos] at hN_lt
    linarith
  have hδ_le_one : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδ_lt_min (min_le_left 1 r))
  have hδ_lt_r : δ < r := lt_of_lt_of_le hδ_lt_min (min_le_right 1 r)
  let ψ : ℝ → ℂ := fun x => (fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * φ x
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := by
    intro x
    simp only [ψ]
    have hcoe : (fourier (T := 2 * Real.pi) (-(n : ℤ))) ((x + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) := by
      rw [fourier_coe_apply, fourier_coe_apply]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have harg : (2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑(x + 2 * Real.pi) / ↑(2 * Real.pi) : ℂ) =
          (2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑(2 * Real.pi)) + (-(n : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hcoe, hφ_per x]
  have hψ_shift : ∀ x : ℝ,
      ψ (x + δ) = -((fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * φ (x + δ)) := by
    intro x
    dsimp only [ψ, δ]
    rw [fourier_coe_shift n hn_ne x, neg_mul]
  have hint_eq : ∫ x in (0 : ℝ)..2 * Real.pi, ψ x = ∫ x in (0 : ℝ)..2 * Real.pi, ψ (x + δ) := by
    symm
    rw [intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm δ (2 * Real.pi)] using (hψ_per.intervalIntegral_add_eq δ 0)
  have hψ_cont : Continuous ψ := by
    refine Continuous.mul ?_ hφ_cont
    simp_rw [fourier_coe_apply]
    continuity
  have hψ_shift_cont : Continuous (fun x => ψ (x + δ)) := hψ_cont.comp (continuous_id.add continuous_const)
  have h2int : (2 : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, ψ x =
      ∫ x in (0 : ℝ)..2 * Real.pi,
        (fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * (φ x - φ (x + δ)) := by
    calc
      (2 : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, ψ x
          = (∫ x in (0 : ℝ)..2 * Real.pi, ψ x) + (∫ x in (0 : ℝ)..2 * Real.pi, ψ x) := two_mul _
      _ = (∫ x in (0 : ℝ)..2 * Real.pi, ψ x) + (∫ x in (0 : ℝ)..2 * Real.pi, ψ (x + δ)) := by rw [← hint_eq]
      _ = (∫ x in (0 : ℝ)..2 * Real.pi, ψ x) - (∫ x in (0 : ℝ)..2 * Real.pi, -ψ (x + δ)) := by
            rw [intervalIntegral.integral_neg, sub_neg_eq_add]
      _ = ∫ x in (0 : ℝ)..2 * Real.pi, (ψ x - (-ψ (x + δ))) :=
            (intervalIntegral.integral_sub (hψ_cont.intervalIntegrable 0 (2 * Real.pi))
              ((hψ_shift_cont.neg).intervalIntegrable 0 (2 * Real.pi))).symm
      _ = ∫ x in (0 : ℝ)..2 * Real.pi,
            (fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * (φ x - φ (x + δ)) := by
            refine intervalIntegral.integral_congr (fun x _ => ?_)
            rw [hψ_shift x]
            simp only [ψ]
            ring
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hdiff_cont : Continuous (fun x => ‖φ x - φ (x + δ)‖) :=
    (hφ_cont.sub (hφ_cont.comp (continuous_id.add continuous_const))).norm
  have hbound_x : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖φ x - φ (x + δ)‖ ≤ ε := by
    intro x hx
    have hx1 : x ∈ Set.Icc (-1 : ℝ) (2 * Real.pi + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx2 : x + δ ∈ Set.Icc (-1 : ℝ) (2 * Real.pi + 1) :=
      ⟨by linarith [hx.1, hδ_pos], by linarith [hx.2, hδ_le_one]⟩
    have hdist : dist x (x + δ) < r := by
      rw [Real.dist_eq]
      simpa [abs_of_pos hδ_pos] using hδ_lt_r
    rw [← Complex.dist_eq]
    exact le_of_lt (hr _ hx1 _ hx2 hdist)
  have hnorm_int : 2 * ‖∫ x in (0 : ℝ)..2 * Real.pi, ψ x‖ ≤ (2 * Real.pi) * ε := by
    have hlhs : 2 * ‖∫ x in (0 : ℝ)..2 * Real.pi, ψ x‖ =
        ‖(2 : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, ψ x‖ := by
      rw [norm_mul]
      simp
    rw [hlhs, h2int]
    calc
      ‖∫ x in (0 : ℝ)..2 * Real.pi,
          (fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * (φ x - φ (x + δ))‖
          ≤ ∫ x in (0 : ℝ)..2 * Real.pi,
              ‖(fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * (φ x - φ (x + δ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm h2pi_nonneg
      _ = ∫ x in (0 : ℝ)..2 * Real.pi, ‖φ x - φ (x + δ)‖ := by
            refine intervalIntegral.integral_congr (fun x _ => ?_)
            rw [norm_mul, norm_fourier_coe, one_mul]
      _ ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, ε := by
            refine intervalIntegral.integral_mono_on h2pi_nonneg
              (hdiff_cont.intervalIntegrable 0 (2 * Real.pi))
              intervalIntegrable_const hbound_x
      _ = (2 * Real.pi) * ε := by simp [sub_zero]
  have hcoeff_bound : ‖OMA.S_mo_338042.coeff φ n‖ ≤ ε / 2 := by
    dsimp only [ψ] at hnorm_int
    rw [coeff_eq_integral_2pi, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    calc
      1 / (2 * Real.pi) * ‖∫ x in (0 : ℝ)..2 * Real.pi,
          (fourier (T := 2 * Real.pi) (-(n : ℤ))) (x : AddCircle (2 * Real.pi)) * φ x‖
          ≤ 1 / (2 * Real.pi) * (Real.pi * ε) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

private lemma tendsto_pow_mul_coeff :
    ∀ (k : ℕ) (φ : ℝ → ℂ),
      Function.Periodic φ (2 * Real.pi) → ContDiff ℝ k φ →
      Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖OMA.S_mo_338042.coeff φ n‖) atTop (𝓝 0) := by
  intro k
  induction k with
  | zero =>
      intro φ hφ_per hφ_cd
      simpa using tendsto_coeff_zero_of_continuous hφ_per hφ_cd.continuous
  | succ m ih =>
      intro φ hφ_per hφ_cd
      have hφ_cd' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) φ := by simpa using hφ_cd
      have hcd_succ := contDiff_succ_iff_deriv.mp hφ_cd'
      have hd : Differentiable ℝ φ := hcd_succ.1
      have hcd_deriv : ContDiff ℝ m (deriv φ) := hcd_succ.2.2
      have hc_deriv : Continuous (deriv φ) := hcd_deriv.continuous
      have hih := ih (deriv φ) (periodic_deriv hφ_per) hcd_deriv
      refine hih.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : n ≠ 0 := by omega
      have hstep := mul_coeff_deriv hφ_per hd hc_deriv hn_ne
      calc
        (n : ℝ) ^ m * ‖OMA.S_mo_338042.coeff (deriv φ) n‖
            = (n : ℝ) ^ m * ((n : ℝ) * ‖OMA.S_mo_338042.coeff φ n‖) := by rw [hstep]
        _ = (n : ℝ) ^ (m + 1) * ‖OMA.S_mo_338042.coeff φ n‖ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _ hg_per hf_cd hg_cd
  have hcomp_per : Function.Periodic (fun x => (f (g x) : ℂ)) (2 * Real.pi) := by
    intro x
    simp [hg_per x]
  have hcomp_cd : ContDiff ℝ k (fun x => (f (g x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hf_cd.comp hg_cd)
  exact tendsto_pow_mul_coeff k (fun x => (f (g x) : ℂ)) hcomp_per hcomp_cd
