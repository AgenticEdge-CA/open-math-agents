import OMAStatements.S_arxiv_2606_28850

open OMA.S_arxiv_2606_28850
open Set

private theorem positive_zero_between {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : Continuous f) (h₀ : f 0 < 0) (h₁ : 0 ≤ f R) :
    ∃ k > 0, f k = 0 := by
  obtain ⟨k, hk, hfk⟩ := intermediate_value_Icc hR hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f R) from ⟨h₀.le, h₁⟩)
  refine ⟨k, lt_of_le_of_ne hk.1 ?_, hfk⟩
  rintro rfl
  exact h₀.ne hfk

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hω
  let a : ℝ := ω - c ^ (2 : ℕ) / 4
  change (∃! k : ℝ, 0 < k ∧ turning a b c p k = 0) ∧
    (∀ k > 0, turning a b c p k = 0 → 0 < reaction a b c p k)
  have had : 0 < a ∨ (a = 0 ∧ 0 < c) := by
    rcases hω with h | ⟨h, _, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hc⟩
  have ha : 0 ≤ a := had.elim le_of_lt (fun h => h.1.ge)
  have hp₂ : 0 < p - 2 := by linarith
  let B : ℝ := 2 * b / (p + 2)
  have hB : 0 ≤ B := div_nonneg (by positivity) (by linarith)
  let g (t : ℝ) := -c / 4 + t ^ (2 : ℕ) / 16 + B * t ^ (p - 2)
  have hfactor (t : ℝ) (ht : 0 < t) :
      turning a b c p t = -a + t ^ (2 : ℕ) * g t := by
    have hpow : t ^ p = t ^ (p - 2) * t ^ (2 : ℕ) := by
      conv_lhs => rw [show p = (p - 2) + 2 by ring]
      rw [Real.rpow_add ht, show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]
    unfold turning g B
    rw [hpow]
    ring
  have hgcont : Continuous g := by
    unfold g
    exact (continuous_const.add ((continuous_id.pow 2).div_const 16)).add
      (continuous_const.mul (Real.continuous_rpow_const hp₂.le))
  have hglt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : g x < g y := by
    have hsq : x ^ 2 < y ^ 2 := by gcongr
    have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy.le hp₂.le) hB
    dsimp [g]
    linarith
  let R : ℝ := 4 * Real.sqrt (a + |c| + 1)
  have hsqrt : (Real.sqrt (a + |c| + 1)) ^ 2 = a + |c| + 1 :=
    Real.sq_sqrt (by positivity)
  have hR2 : R ^ 2 = 16 * (a + |c| + 1) := by
    dsimp [R]
    nlinarith only [hsqrt]
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have habs := le_abs_self c
  have habs₀ := abs_nonneg c
  have hR1 : 1 ≤ R ^ 2 := by linarith
  have hR : 0 < R := by
    by_contra! h
    have he : R = 0 := le_antisymm h hR₀
    rw [he] at hR1
    norm_num at hR1
  have hgR : a < g R := by
    have hterm : 0 ≤ B * R ^ (p - 2) :=
      mul_nonneg hB (Real.rpow_nonneg hR₀ _)
    dsimp [g]
    linarith
  have hturnR : 0 ≤ turning a b c p R := by
    rw [hfactor R hR]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) (ha.trans hgR.le), hgR]
  have hex : ∃ k > 0, turning a b c p k = 0 := by
    rcases had with ha' | ⟨ha', hc⟩
    · have hcont : Continuous (turning a b c p) := by
        unfold turning
        exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).add
          ((continuous_id.pow 4).div_const 16)).add
          (continuous_const.mul (Real.continuous_rpow_const (by linarith)))
      have hzero : turning a b c p 0 < 0 := by
        simpa [turning, Real.zero_rpow (show p ≠ 0 by linarith)] using neg_neg_of_pos ha'
      exact positive_zero_between hR₀ hcont hzero hturnR
    · have hzero : g 0 < 0 := by
        simp [g, Real.zero_rpow hp₂.ne']
        linarith
      obtain ⟨k, hk, hgk⟩ := positive_zero_between hR₀ hgcont hzero (ha.trans hgR.le)
      exact ⟨k, hk, by rw [hfactor k hk, ha', hgk]; ring⟩
  have hno_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (hxz : turning a b c p x = 0) (hyz : turning a b c p y = 0) :
      ¬ x < y := by
    intro hxy
    have hxg : x ^ 2 * g x = a := by linarith only [hxz, hfactor x hx]
    have hyg : y ^ 2 * g y = a := by linarith only [hyz, hfactor y hy]
    have hsqx : 0 < x ^ 2 := by positivity
    have hgx : 0 ≤ g x := by
      by_contra! h
      exact (mul_neg_of_pos_of_neg hsqx h).not_ge (hxg ▸ ha)
    have hsq : x ^ 2 ≤ y ^ 2 := by gcongr
    have hmul := mul_le_mul_of_nonneg_right hsq hgx
    have hstrict := mul_lt_mul_of_pos_left (hglt hx hxy) (show 0 < y ^ 2 by positivity)
    linarith only [hxg, hyg, hmul, hstrict]
  constructor
  · obtain ⟨k, hk, hkz⟩ := hex
    exact ⟨k, ⟨hk, hkz⟩, fun x ⟨hx, hxz⟩ =>
      le_antisymm (le_of_not_gt (hno_pair hk hx hkz hxz))
        (le_of_not_gt (hno_pair hx hk hxz hkz))⟩
  · intro k hk hkz
    have hcoeff : 2 * B ≤ b := by
      have hd : 0 < p + 2 := by linarith
      have hprod : 0 ≤ b * (p - 2) := mul_nonneg hb hp₂.le
      dsimp [B]
      rw [← mul_div_assoc, div_le_iff₀ hd]
      nlinarith only [hprod]
    have hkp : k ^ (p + 1) = k ^ p * k := by rw [Real.rpow_add hk, Real.rpow_one]
    have hterm : 0 ≤ (b - 2 * B) * k ^ p * k :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hk.le _)) hk.le
    have hidentity : reaction a b c p k - 2 * k * turning a b c p k =
        a * k + k ^ (5 : ℕ) / 16 + (b - 2 * B) * k ^ p * k := by
      unfold reaction turning B
      rw [hkp]
      ring
    have hpos : 0 < k ^ (5 : ℕ) / 16 := by positivity
    rw [hkz] at hidentity
    linarith only [hidentity, mul_nonneg ha hk.le, hpos, hterm]
