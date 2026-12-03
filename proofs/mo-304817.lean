import OMAStatements.S_mo_304817

open scoped BigOperators
open OMA.S_mo_304817

private lemma binary_score_bound (a b c : ℤ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    5 * (7 * a + 13 * b + 19 * c) ^ 2 < 51 ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h
  all_goals norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro claim
  let d := Real.sqrt 579
  let r := Real.sqrt 5
  let x : Fin 3 → ℝ := ![7 / d, 13 / d, 19 / d]
  let w : Fin 3 → ℤ := ![0, 1, 2]
  have hd : 0 < d := by dsimp [d]; positivity
  have hd_sq : d ^ 2 = 579 := Real.sq_sqrt (by norm_num)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx : (∑ i, x i ^ 2) = 1 := by
    simp [Fin.sum_univ_succ, x, div_pow]
    rw [hd_sq]
    norm_num
  have hw_norm : normSq w = 5 := by
    norm_num [normSq, Fin.sum_univ_succ, w]
  have hw : admissible r w := by
    unfold admissible
    rw [hw_norm, hr_sq]
    norm_num
  obtain ⟨y, hy, hmax, t, ht, ht_round⟩ := claim 3 x r hx hr ⟨w, hw⟩
  let a := y 0
  let b := y 1
  let c := y 2
  have hn : normSq y = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [normSq, Fin.sum_univ_succ, a, b, c, add_assoc]
  have hy_pos := hy.1
  have hy_bound : normSq y ≤ 5 := by
    have h := hy.2
    rw [hr_sq] at h
    exact_mod_cast h
  rw [hn] at hy_bound
  let s := t / d
  have hs : 0 ≤ s := div_nonneg ht hd.le
  have scale (k : ℝ) : t * (k / d) = k * s := by
    dsimp [s]
    ring
  have hround_a : |7 * s - (a : ℝ)| ≤ 1 / 2 := by
    rw [← scale 7]
    exact ht_round 0
  have hround_b : |13 * s - (b : ℝ)| ≤ 1 / 2 := by
    rw [← scale 13]
    exact ht_round 1
  have hround_c : |19 * s - (c : ℝ)| ≤ 1 / 2 := by
    rw [← scale 19]
    exact ht_round 2
  obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp hround_a
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hround_b
  obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hround_c
  have nonneg_coord (k : ℤ) (u : ℝ) (hu : 0 ≤ u)
      (hk : u - (k : ℝ) ≤ 1 / 2) : 0 ≤ k := by
    by_contra! h
    have hm : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  have ha : 0 ≤ a := nonneg_coord a _ (by positivity) ha_hi
  have hb : 0 ≤ b := nonneg_coord b _ (by positivity) hb_hi
  have hc : 0 ≤ c := nonneg_coord c _ (by positivity) hc_hi
  -- If the last coordinate reaches two, the first two must already be positive.
  have hc' : c ≤ 1 := by
    by_contra! h
    have hc_ge : (2 : ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
    have ha_ge : 1 ≤ a := by
      by_contra! h'
      have ha_zero : a = 0 := by omega
      rw [ha_zero] at ha_hi
      push_cast at ha_hi
      linarith
    have hb_ge : 1 ≤ b := by
      by_contra! h'
      have hb_zero : b = 0 := by omega
      rw [hb_zero] at hb_hi
      push_cast at hb_hi
      linarith
    have ha_sq : (1 : ℤ) ≤ a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
    have hb_sq : (1 : ℤ) ≤ b ^ 2 := by nlinarith [sq_nonneg (b - 1)]
    have hc_sq : (4 : ℤ) ≤ c ^ 2 := by
      have : 2 ≤ c := by omega
      nlinarith [sq_nonneg (c - 2)]
    omega
  have hc_le : (c : ℝ) ≤ 1 := by exact_mod_cast hc'
  have ha' : a ≤ 1 := by
    by_contra! h
    have : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    linarith
  have hb' : b ≤ 1 := by
    by_contra! h
    have : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    linarith
  have hbin := binary_score_bound a b c ha ha' hb hb' hc hc' (hn ▸ hy_pos)
  rw [← hn] at hbin
  have hbin_real : 5 * (7 * (a : ℝ) + 13 * (b : ℝ) + 19 * (c : ℝ)) ^ 2 <
      51 ^ 2 * (normSq y : ℝ) := by exact_mod_cast hbin
  let q := Real.sqrt (normSq y : ℝ)
  have hy_pos_real : 0 < (normSq y : ℝ) := by exact_mod_cast hy_pos
  have hq : 0 < q := Real.sqrt_pos.mpr hy_pos_real
  have hq_sq : q ^ 2 = (normSq y : ℝ) := Real.sq_sqrt hy_pos_real.le
  have score_form (z : Fin 3 → ℤ) :
      score x z =
        (7 * (z 0 : ℝ) + 13 * (z 1 : ℝ) + 19 * (z 2 : ℝ)) /
          (d * Real.sqrt (normSq z : ℝ)) := by
    simp [score, Fin.sum_univ_succ, x]
    ring
  have hcomp := hmax w hw
  rw [score_form w, score_form y, hw_norm] at hcomp
  change (7 * (w 0 : ℝ) + 13 * (w 1 : ℝ) + 19 * (w 2 : ℝ)) / (d * r) ≤
    (7 * (a : ℝ) + 13 * (b : ℝ) + 19 * (c : ℝ)) / (d * q) at hcomp
  have hw0 : w 0 = 0 := rfl
  have hw1 : w 1 = 1 := rfl
  have hw2 : w 2 = 2 := rfl
  norm_num [hw0, hw1, hw2] at hcomp
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap] at hcomp
  have hcross := (div_le_div_iff_of_pos_right hd).mp hcomp
  have hprod := (div_le_div_iff₀ hr hq).mp hcross
  have hsq := mul_self_le_mul_self (show 0 ≤ 51 * q by positivity) hprod
  rw [← hq_sq] at hbin_real
  have hdiff :
      ((7 * (a : ℝ) + 13 * (b : ℝ) + 19 * (c : ℝ)) * r) ^ 2 <
        (51 * q) ^ 2 := by
    rw [mul_pow, mul_pow, hr_sq, mul_comm _ (5 : ℝ)]
    exact hbin_real
  simp only [pow_two] at hdiff
  exact (not_lt_of_ge hsq) hdiff
