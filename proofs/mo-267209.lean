import OMAStatements.S_mo_267209
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private lemma reciprocal_bound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) / b ≤ 1 / a :=
  div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast ha) (by exact_mod_cast hab)

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  constructor
  · intro p q r hp hpq hqr hsum
    have upper (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
        (hap : a ≤ p) (hbq : b ≤ q) (hcr : c ≤ r)
        (h : (1 : ℚ) / a + 1 / b + 1 / c ≤ 1 - 1 / 42) :
        (1 : ℚ) / 42 ≤ 1 - ((1 : ℚ) / p + 1 / q + 1 / r) := by
      linarith only [reciprocal_bound ha hap, reciprocal_bound hb hbq,
        reciprocal_bound hc hcr, h]
    by_cases hp4 : 4 ≤ p
    · exact upper 4 4 4 (by omega) (by omega) (by omega)
        hp4 (by omega) (by omega) (by norm_num)
    by_cases hp3 : 3 ≤ p
    · have hr4 : 4 ≤ r := by
        by_contra! hr
        have heqp : p = 3 := by omega
        have heqq : q = 3 := by omega
        have heqr : r = 3 := by omega
        norm_num [heqp, heqq, heqr] at hsum
      exact upper 3 3 4 (by omega) (by omega) (by omega)
        hp3 (by omega) hr4 (by norm_num)
    have hp2 : p = 2 := by omega
    by_cases hq5 : 5 ≤ q
    · exact upper 2 5 5 (by omega) (by omega) (by omega)
        hp hq5 (by omega) (by norm_num)
    by_cases hq4 : q = 4
    · have hr5 : 5 ≤ r := by
        by_contra! hr
        have heqr : r = 4 := by omega
        norm_num [hp2, hq4, heqr] at hsum
      exact upper 2 4 5 (by omega) (by omega) (by omega)
        hp (by omega) hr5 (by norm_num)
    by_cases hq3 : q = 3
    · have hr7 : 7 ≤ r := by
        by_contra! hr
        have hrecip := reciprocal_bound (a := r) (b := 6) (by omega) (by omega)
        norm_num [hp2, hq3] at hsum hrecip
        linarith only [hsum, hrecip]
      exact upper 2 3 7 (by omega) (by omega) (by omega)
        hp (by omega) hr7 (by norm_num)
    have hq2 : q = 2 := by omega
    have hnonneg : (0 : ℚ) ≤ 1 / (r : ℚ) := by positivity
    norm_num [hp2, hq2] at hsum
    linarith only [hsum, hnonneg]
  · norm_num
