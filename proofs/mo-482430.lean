import OMAStatements.S_mo_482430

-- Credit: @AgenticEdge-CA

open Filter Asymptotics Finset
open scoped Topology BigOperators

namespace OMA.MO482430

private lemma factorial_bound {r : ℕ} (hr : 0 < r) :
    (r.factorial : ℝ) ≤ (Real.exp 1) * r * (r / Real.exp 1 : ℝ) ^ r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : Real.sqrt (2 * (r : ℝ)) ≤ Real.sqrt 2 * r := by
    calc
      Real.sqrt (2 * (r : ℝ)) ≤ Real.sqrt (2 * (r : ℝ)^2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ (r : ℝ) by positivity)]
      _ = Real.sqrt 2 * r := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
  have hseq : Stirling.stirlingSeq r ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one, div_le_iff₀ (by positivity)] at hseq
  calc
    (r.factorial : ℝ) ≤ Real.exp 1 / Real.sqrt 2 *
        (Real.sqrt (2 * (r : ℝ)) * (r / Real.exp 1 : ℝ)^r) := hseq
    _ ≤ Real.exp 1 / Real.sqrt 2 *
        ((Real.sqrt 2 * r) * (r / Real.exp 1 : ℝ)^r) := by gcongr
    _ = _ := by field_simp

private lemma factorial_shift {r : ℕ} (hr : 8 ≤ r) {j : ℕ} (hj : j ≤ 8) :
    ((r+j).factorial : ℝ) ≤ (2 * (r : ℝ))^j * r.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have h : (↑(r + j + 1) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (show r+j+1 ≤ 2*r by omega)
    rw [mul_assoc]
    exact mul_le_mul h (ih (by omega)) (by positivity) (by positivity)

-- Every factor in the descending product is at least r² − 8.
private lemma choose_bound {r : ℕ} (hr : 32 ≤ r) :
    ((r : ℝ)^2)^(r+8) ≤ 2 * ((r+8).factorial : ℝ) * ((r*(r+1)).choose (r+8) : ℝ) := by
  have hr' : (32 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < (r : ℝ)^2 := by positivity
  have h8 : (8 : ℝ) ≤ (r : ℝ)^2 := by nlinarith
  have hb : (1/2 : ℝ) ≤ (1 + (-(8 / (r : ℝ)^2)))^(r+8) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [div_le_one_of_le₀ h8 hp.le] :
      (-2 : ℝ) ≤ -(8 / (r : ℝ)^2)) (r+8))
    push_cast
    have hh : (r : ℝ) * 16 + 128 ≤ (r : ℝ)^2 := by nlinarith
    have hdiv : ((r : ℝ) * 16 + 128) / (r : ℝ)^2 ≤ 1 := (div_le_one₀ hp).mpr hh
    calc
      (1/2 : ℝ) ≤ 1 - ((r : ℝ) * 16 + 128) / (r : ℝ)^2 / 2 := by linarith
      _ = _ := by ring
  have hpow : ((r : ℝ)^2)^(r+8) ≤ 2 * ((r : ℝ)^2 - 8)^(r+8) := by
    have h := mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le (r+8))
    rw [← mul_pow] at h
    have he : (1 + -(8 / (r : ℝ)^2)) * (r : ℝ)^2 = (r : ℝ)^2 - 8 := by
      field_simp; ring
    rw [he] at h
    linarith
  have hprod : ((r : ℝ)^2 - 8)^(r+8) ≤ ((r*(r+1)).descFactorial (r+8) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc
      _ = ∏ i ∈ range (r+8), ((r : ℝ)^2 - 8) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro i hi
          linarith
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have hir : i ≤ r*(r+1) := by nlinarith [Nat.zero_le (r-32), Nat.sub_add_cancel hr]
          rw [Nat.cast_sub hir]
          push_cast
          have hi'' : (i : ℝ) ≤ (r : ℝ)+8 := by exact_mod_cast hi'.le
          nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hprod
  linarith

-- The factorial bounds leave a factor of L^8 after extracting the exponential.
private lemma weighted_bound {r : ℕ} {L : ℝ} (hr : 32 ≤ r) (hL : 0 ≤ L)
    (hrlo : (r : ℝ) ≤ Real.exp 2 * L) (hrhi : Real.exp 2 * L ≤ (r : ℝ) + 1) :
    L^8 * Real.exp (Real.exp 2 * L) / (1024 * Real.exp 1 ^ 4) ≤
      ((r*(r+1)).choose (r+8) : ℝ) * L^(r+8) /
        (((r+1).factorial : ℝ) * r.factorial) := by
  let R : ℝ := r
  let e := Real.exp 1
  let A := R/e
  let f (j : ℕ) : ℝ := j.factorial
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (show 1 ≤ r by omega)
  have he : 0 < e := Real.exp_pos _
  have hA : 0 < A := div_pos (by linarith) he
  have he2 : Real.exp 2 = e^2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
  have hepow : e^r = Real.exp R := by rw [← Real.exp_nat_mul]; simp [R]
  let B := L^8 * Real.exp (Real.exp 2 * L) / (1024 * e^4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 < f (r+8) := by dsimp [f]; exact_mod_cast Nat.factorial_pos (r+8)
  have hG : 0 < f (r+1) * f r := by
    dsimp [f]
    positivity
  have hden : 2 * f (r+8) * (f (r+1) * f r) ≤
      1024 * e^3 * R^12 * A^(3*r) := by
    have h₈ : f (r+8) ≤ (2*R)^8 * f r := factorial_shift (by omega) (by omega)
    have h₁ : f (r+1) ≤ (2*R)^1 * f r := factorial_shift (by omega) (by omega)
    have hf : f r ≤ e * R * A^r := factorial_bound (by omega)
    calc
      _ ≤ 2 * ((2*R)^8 * f r) * (((2*R)^1 * f r) * f r) := by gcongr
      _ = 1024 * R^9 * (f r)^3 := by ring
      _ ≤ 1024 * R^9 * (e * R * A^r)^3 := by gcongr
      _ = _ := by rw [Nat.mul_comm 3 r, pow_mul]; ring
  have hbase : A^3 * e ≤ R^2 * L := by
    rw [he2] at hrlo
    have hL' : R / e^2 ≤ L := (div_le_iff₀ (by positivity)).2 (by linarith)
    calc
      _ = R^2 * (R / e^2) := by dsimp [A]; field_simp
      _ ≤ R^2 * L := mul_le_mul_of_nonneg_left hL' (sq_nonneg R)
  have hExp : Real.exp (Real.exp 2 * L) ≤ Real.exp R * e := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hrhi
  have hnum : R^12 * L^8 * (A^(3*r) * Real.exp R) ≤ (R^2)^(r+8) * L^(r+8) := by
    calc
      _ = R^12 * L^8 * (A^3 * e)^r := by
        rw [mul_pow, pow_mul A 3 r, hepow]
      _ ≤ R^12 * L^8 * (R^2 * L)^r := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase r) (by positivity)
      _ ≤ R^16 * L^8 * (R^2 * L)^r := by gcongr; norm_num
      _ = _ := by rw [mul_pow, pow_add (R^2), pow_add L]; ring
  have hcross : B * (2 * f (r+8) * (f (r+1) * f r)) ≤
      (R^2)^(r+8) * L^(r+8) := by
    calc
      _ ≤ B * (1024 * e^3 * R^12 * A^(3*r)) := mul_le_mul_of_nonneg_left hden hB
      _ = (Real.exp (Real.exp 2 * L) / e) * (R^12 * L^8 * A^(3*r)) := by
        dsimp [B]
        field_simp
      _ ≤ Real.exp R * (R^12 * L^8 * A^(3*r)) := by
        apply mul_le_mul_of_nonneg_right ((div_le_iff₀ he).2 hExp)
        positivity
      _ = R^12 * L^8 * (A^(3*r) * Real.exp R) := by ring
      _ ≤ _ := hnum
  have hchoose := mul_le_mul_of_nonneg_right (choose_bound hr) (pow_nonneg hL (r+8))
  change B ≤ _ / (f (r+1) * f r)
  apply (le_div_iff₀ hG).2
  apply le_of_mul_le_mul_left _ (show 0 < 2 * f (r+8) by positivity)
  calc
    _ = B * (2 * f (r+8) * (f (r+1) * f r)) := by ring
    _ ≤ (R^2)^(r+8) * L^(r+8) := hcross
    _ ≤ 2 * f (r+8) * (((r*(r+1)).choose (r+8) : ℝ) * L^(r+8)) := by
      simpa only [mul_assoc] using hchoose

open OMA.S_mo_482430

private lemma total_lower {n r : ℕ} (hn : 0 < n) (hr : 32 ≤ r)
    (hk : r+1 < ⌈cutoff n⌉₊) :
    ((r*(r+1)).choose (r+8) : ℝ) * Real.log n ^ (r+8) /
      (((r+1).factorial : ℝ) * r.factorial) / (n : ℝ)^8 ≤ total n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hrs : r+8 ≤ (r+1)*r := by nlinarith [Nat.sub_add_cancel hr]
  calc
    _ = (n : ℝ)^((r+1)+r) / (((r+1).factorial : ℝ) * r.factorial) *
          (((r+1)*r).choose (r+8) : ℝ) * (Real.log n / n)^(r+8) / (n : ℝ)^(r+1) := by
      rw [Nat.mul_comm (r+1) r, div_pow]
      simp only [pow_add]
      field_simp
    _ = (n : ℝ)^((r+1)+r) / (((r+1).factorial : ℝ) * r.factorial) *
          ((((r+1)*r).choose (r+8) : ℝ) * (Real.log n / n)^(r+8)) / (n : ℝ)^(r+1) := by
      ring
    _ ≤ total n := by
      unfold total
      apply le_trans ?_ (Finset.single_le_sum (f := fun a => _) (fun a ha => by positivity)
        (Finset.mem_range.mpr (by omega : r < ⌈cutoff n⌉₊)))
      apply le_trans ?_ (Finset.single_le_sum (f := fun k => _) (fun k hk => by positivity)
        (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩))
      gcongr
      exact Finset.single_le_sum (f := fun s : ℕ => (((r+1)*r).choose s : ℝ) *
        (Real.log n / n)^s) (fun s hs => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hrs⟩)

-- The logarithmic choice of r eventually fits both cutoffs.
private lemma eventually_indices :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧ Real.exp 1 ≤ Real.log n ∧
      32 ≤ ⌊Real.exp 2 * Real.log n⌋₊ ∧ ⌊Real.exp 2 * Real.log n⌋₊+1 < ⌈cutoff n⌉₊ := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hlam : Tendsto (fun n : ℕ => Real.exp 2 * Real.log n) atTop atTop :=
    hlog.const_mul_atTop' (Real.exp_pos _)
  have hpow := (Real.isLittleO_pow_log_id_atTop (n := 3)).def
    (show 0 < 1 / (Real.exp 2 + 1) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop (Real.exp 1),
    hlam.eventually_ge_atTop (32 : ℝ), hcast.eventually hpow] with n hn hL h32 hsmall
  let L := Real.log (n : ℝ)
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans hL
  have hLpos : 0 < L := by linarith
  have hlog2 : 1 ≤ Real.log (L^2) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hL.trans (by nlinarith [sq_nonneg (L-1)]))
  refine ⟨hn, hL, Nat.le_floor (by exact_mod_cast h32), Nat.lt_ceil.mpr ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  have hfloor := Nat.floor_le (show 0 ≤ Real.exp 2 * L by positivity)
  have hsmall' : (Real.exp 2 + 1) * L^3 ≤ (n : ℝ) := by
    change ‖L^3‖ ≤ (1 / (Real.exp 2 + 1)) * ‖(n : ℝ)‖ at hsmall
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hLpos.le 3),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_div, inv_mul_eq_div] at hsmall
    have hh := (le_div_iff₀ (show 0 < Real.exp 2 + 1 by positivity)).mp hsmall
    simpa only [mul_comm] using hh
  have hfloor' : (↑⌊Real.exp 2 * Real.log n⌋₊ : ℝ) + 1 ≤ Real.exp 2 * L + 1 := by linarith
  apply lt_of_le_of_lt hfloor'
  unfold cutoff
  change Real.exp 2 * L + 1 < 8 * (n : ℝ) * Real.log (L^2) / L^2
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ ≤ (Real.exp 2 + 1) * L^3 := by
      have hh : L^2 ≤ L^3 := by gcongr; norm_num
      nlinarith
    _ ≤ (n : ℝ) := hsmall'
    _ < 8 * (n : ℝ) * Real.log (L^2) := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hlog2)]

private lemma no_bigO :
    ¬ (total =O[atTop] (fun n : ℕ => (n : ℝ) ^ (Real.exp 2 - 8))) := by
  intro h
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  let D := 1024 * Real.exp 1 ^ 4
  have hD : 0 < D := by dsimp [D]; positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hdata := eventually_indices.and (hC.and (hlog.eventually_ge_atTop (C * D + 1)))
  obtain ⟨n, ⟨hn, hL, hr, hk⟩, hu, hlarge⟩ := hdata.exists
  let L := Real.log (n : ℝ)
  let r := ⌊Real.exp 2 * L⌋₊
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw := weighted_bound (r := r) (L := L) hr (by linarith)
    (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le
  have hl := (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (n : ℝ)^8)).trans
    (total_lower hn hr hk)
  have hscale : Real.exp (Real.exp 2 * L) / (n : ℝ)^8 =
      (n : ℝ) ^ (Real.exp 2 - 8) := by
    rw [Real.rpow_def_of_pos hn', ← Real.exp_log hn' (x := (n : ℝ))]
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    dsimp [L]
    simp only [Real.log_exp]
    ring
  have hl' : (L^8 / D) * (n : ℝ) ^ (Real.exp 2 - 8) ≤ total n := by
    rw [← hscale]
    calc
      _ = L^8 * Real.exp (Real.exp 2 * L) / D / (n : ℝ)^8 := by ring
      _ ≤ total n := hl
  have hpos : 0 < (n : ℝ) ^ (Real.exp 2 - 8) := Real.rpow_pos_of_pos hn' _
  have hu' : total n ≤ C * (n : ℝ) ^ (Real.exp 2 - 8) := by
    simp only [Real.norm_eq_abs, abs_of_pos hpos] at hu
    exact (le_abs_self _).trans hu
  have hlim := le_of_mul_le_mul_right (hl'.trans hu') hpos
  have hbound := (div_le_iff₀ hD).mp hlim
  have hpow : L ≤ L^8 := by
    conv_lhs => rw [← pow_one L]
    exact pow_le_pow_right₀ hL1 (by norm_num)
  linarith

end OMA.MO482430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := by
  exact OMA.MO482430.no_bigO
