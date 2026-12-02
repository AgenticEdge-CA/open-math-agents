import OMAStatements.S_mo_499443
import Mathlib.RingTheory.Nilpotent.Basic

-- Problem: A natural metric on commutative rings
-- Upstream: formal-conjectures statements/mo-499443.lean:0 (declaration OMA.S_mo_499443.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

private lemma deg_neg {R : Type} [CommRing R] (r : R) :
    OMA.S_mo_499443.deg (-r) = OMA.S_mo_499443.deg r := by
  have hpow : ∀ k : ℕ, (-r) ^ k = 0 ↔ r ^ k = 0 := by
    intro k
    constructor <;> intro h
    · rw [← neg_neg r, neg_pow, h, mul_zero]
    · rw [neg_pow, h, mul_zero]
  have hnil : IsNilpotent (-r) ↔ IsNilpotent r := exists_congr hpow
  have hclass : nilpotencyClass (-r) = nilpotencyClass r := by
    simp only [nilpotencyClass, hpow]
  unfold OMA.S_mo_499443.deg
  by_cases h : IsNilpotent r
  · have h' : IsNilpotent (-r) := hnil.mpr h
    simp only [h, h', hclass, ↓reduceIte]
  · have h' : ¬ IsNilpotent (-r) := fun hc => h (hnil.mp hc)
    simp only [h, h', ↓reduceIte]

private lemma enat_natCast_sub_one (n : ℕ) : (n : ℕ∞) - 1 = ((n - 1 : ℕ) : ℕ∞) := by
  rw [← Nat.cast_one]
  exact (WithTop.coe_sub (a := n) (b := 1)).symm

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have hde : ∀ x y : R, OMA.S_mo_499443.de x y = 0 := by
      intro x y
      have hnil : IsNilpotent (x - y) := ⟨0, Subsingleton.elim _ _⟩
      unfold OMA.S_mo_499443.de OMA.S_mo_499443.deg
      simp only [hnil, ↓reduceIte, nilpotencyClass_eq_zero_of_subsingleton, Nat.cast_zero]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp [hde, Subsingleton.elim x y]
    · intro x y
      simp [hde]
    · intro x y z
      simp [hde]
  · refine ⟨?_, ?_, ?_⟩
    · intro x y
      unfold OMA.S_mo_499443.de OMA.S_mo_499443.deg
      constructor
      · intro h
        by_cases hnil : IsNilpotent (x - y)
        · simp only [hnil, ↓reduceIte] at h
          rw [enat_natCast_sub_one] at h
          have hzero : nilpotencyClass (x - y) - 1 = 0 := by
            exact_mod_cast h
          have hpos : 0 < nilpotencyClass (x - y) := pos_nilpotencyClass_iff.mpr hnil
          have hone : nilpotencyClass (x - y) = 1 := by omega
          exact sub_eq_zero.mp (eq_zero_of_nilpotencyClass_eq_one hone)
        · simp only [hnil, ↓reduceIte] at h
          have htop : (⊤ : ℕ∞) - 1 = ⊤ := rfl
          rw [htop] at h
          exact absurd h (by simp)
      · rintro rfl
        simp [sub_self, IsNilpotent.zero, nilpotencyClass_zero]
    · intro x y
      unfold OMA.S_mo_499443.de
      rw [← neg_sub y x, deg_neg]
    · intro x y z
      unfold OMA.S_mo_499443.de OMA.S_mo_499443.deg
      by_cases hxy : IsNilpotent (x - y)
      · by_cases hyz : IsNilpotent (y - z)
        · have hsum : (x - y) + (y - z) = x - z := sub_add_sub_cancel x y z
          have hpow :
              (x - z) ^ (nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1) = 0 := by
            rw [← hsum]
            exact (Commute.all (x - y) (y - z)).add_pow_add_eq_zero_of_pow_eq_zero
              (pow_nilpotencyClass hxy) (pow_nilpotencyClass hyz)
          have hxz : IsNilpotent (x - z) := ⟨_, hpow⟩
          have hle : nilpotencyClass (x - z) ≤
              nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1 :=
            Nat.sInf_le hpow
          have hpos1 : 0 < nilpotencyClass (x - y) := pos_nilpotencyClass_iff.mpr hxy
          have hpos2 : 0 < nilpotencyClass (y - z) := pos_nilpotencyClass_iff.mpr hyz
          simp only [hxz, hxy, hyz, ↓reduceIte]
          rw [enat_natCast_sub_one, enat_natCast_sub_one, enat_natCast_sub_one]
          have hnat : nilpotencyClass (x - z) - 1 ≤
              (nilpotencyClass (x - y) - 1) + (nilpotencyClass (y - z) - 1) := by
            omega
          exact_mod_cast hnat
        · simp only [hyz, ↓reduceIte]
          have htop : (⊤ : ℕ∞) - 1 = ⊤ := rfl
          rw [htop, add_top]
          exact le_top
      · simp only [hxy, ↓reduceIte]
        have htop : (⊤ : ℕ∞) - 1 = ⊤ := rfl
        rw [htop, top_add]
        exact le_top
