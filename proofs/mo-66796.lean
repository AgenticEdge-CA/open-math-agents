import OMAStatements.S_mo_66796
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Mignotte, Pethő's cubics, section 4.
theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q _ hβ _ hu hQ h₁ h₂ hq hqQ hp hround
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hqsq : 0 < (q : ℝ) ^ 2 := by positivity
  have hsq : (q : ℝ) ^ 2 ≤ Q ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqQ) (show 0 ≤ Q + q by positivity)]
  have hrecip : 1 / Q ^ 2 ≤ 1 / (q : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one hqsq hsq
  have hrecip₁ : 1 / (100 * Q ^ 2) ≤ 1 / (100 * (q : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  by_contra! hsmall
  let L : ℝ := (u : ℝ) * α / β + v + γ / β
  have hL : |L| < 1 / (q : ℝ) ^ 2 := by
    have heq : L = ((u : ℝ) * α + v * β + γ) / β := by
      dsimp [L]
      field_simp
    rw [heq, abs_div]
    exact ((div_lt_iff₀ (abs_pos.mpr hβ)).2 (by
      calc
        |(u : ℝ) * α + v * β + γ| < |β| / Q ^ 2 := hsmall
        _ = 1 / Q ^ 2 * |β| := by ring)).trans_le hrecip
  have hαp : |α / β - (p : ℝ) / q| ≤ 1.01 / (q : ℝ) ^ 2 := by
    calc
      |α / β - (p : ℝ) / q| =
          |(α / β - θ₁) + (θ₁ - (p : ℝ) / q)| := by ring_nf
      _ ≤ |α / β - θ₁| + |θ₁ - (p : ℝ) / q| := abs_add_le _ _
      _ ≤ 1 / (100 * (q : ℝ) ^ 2) + 1 / (q : ℝ) ^ 2 := by
        rw [abs_sub_comm (α / β) θ₁]
        exact add_le_add (h₁.le.trans hrecip₁) hp.le
      _ = 1.01 / (q : ℝ) ^ 2 := by ring
  have huαp : |(u : ℝ) * (α / β - (p : ℝ) / q)| ≤ (1.01 * A) / (q : ℝ) ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ |(u : ℝ)| * (1.01 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hαp (abs_nonneg _)
      _ ≤ A * (1.01 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring
  let z : ℤ := -(u * p + v * (q : ℤ))
  have hz : (q : ℝ) * θ₂ - (z : ℝ) =
      (q : ℝ) * (L + ((u : ℝ) * ((p : ℝ) / q - α / β) + (θ₂ - γ / β))) := by
    push_cast [z]
    dsimp [L]
    field_simp
    ring
  have herr :
      |L + ((u : ℝ) * ((p : ℝ) / q - α / β) + (θ₂ - γ / β))| <
        (1.01 * A + 2) / (q : ℝ) ^ 2 := by
    calc
      _ ≤ |L| + (|(u : ℝ) * ((p : ℝ) / q - α / β)| + |θ₂ - γ / β|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ < 1 / (q : ℝ) ^ 2 + ((1.01 * A) / (q : ℝ) ^ 2 + 1 / (q : ℝ) ^ 2) := by
        have hflip : |(u : ℝ) * ((p : ℝ) / q - α / β)| ≤
            (1.01 * A) / (q : ℝ) ^ 2 := by
          simpa only [abs_mul, abs_sub_comm ((p : ℝ) / q) (α / β)] using huαp
        exact add_lt_add hL (add_lt_add_of_le_of_lt hflip (h₂.trans_le hrecip))
      _ = _ := by ring
  have hdist : (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| <
      1.01 * A + 2 := by
    calc
      _ ≤ (q : ℝ) * |(q : ℝ) * θ₂ - (z : ℝ)| :=
        mul_le_mul_of_nonneg_left (round_le _ z) hqpos.le
      _ = (q : ℝ) ^ 2 * |L + ((u : ℝ) * ((p : ℝ) / q - α / β) + (θ₂ - γ / β))| := by
        rw [hz, abs_mul, abs_of_pos hqpos]
        ring
      _ < _ := by simpa only [mul_comm] using (lt_div_iff₀ hqsq).mp herr
  exact (not_lt_of_ge hround) hdist
