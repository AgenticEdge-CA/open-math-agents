import OMAStatements.S_mo_256412
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.PrincipalIdealDomain

-- Problem: Can one bound the minimal degree of a solution to an inhomogeneous linear equation?
-- Upstream: formal-conjectures statements/mo-256412.lean:0 (declaration OMA.S_mo_256412.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Polynomial in
/-- Weighted filtration on Q[t][s]: s-degree at most i and the s-free part has t-degree at most i. -/
def OMA.filt256412 (i : ℕ) : Submodule ℚ (Polynomial (Polynomial ℚ)) where
  carrier := {p | p.natDegree ≤ i ∧ (p.coeff 0).natDegree ≤ i}
  add_mem' := by
    intro a b ha hb
    refine ⟨(natDegree_add_le a b).trans (max_le ha.1 hb.1), ?_⟩
    rw [coeff_add]
    exact (natDegree_add_le _ _).trans (max_le ha.2 hb.2)
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    refine ⟨(natDegree_smul_le c a).trans ha.1, ?_⟩
    rw [coeff_smul]
    exact (natDegree_smul_le c _).trans ha.2

theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  refine ⟨?_, inferInstance, inferInstance, OMA.filt256412, ?_, ?_, ?_, ?_, ?_⟩
  · intro K M _ _ _ F hF hex hN φ i
    let f : ℕ →o Submodule K (F i) :=
      ⟨fun j => ((F j).map φ).comap (F i).subtype,
        fun a b hab => Submodule.comap_mono (Submodule.map_mono (hF hab))⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (hN i) f
    refine ⟨n, ?_⟩
    rintro m hm ⟨x, hx⟩
    obtain ⟨k, hk⟩ := hex x
    have h1 : (⟨m, hm⟩ : F i) ∈ f (max n k) := by
      change (F i).subtype ⟨m, hm⟩ ∈ (F (max n k)).map φ
      exact ⟨x, hF (le_max_right n k) hk, hx⟩
    rw [← hn (max n k) (le_max_left n k)] at h1
    change (F i).subtype ⟨m, hm⟩ ∈ (F n).map φ at h1
    obtain ⟨y, hy, hy2⟩ := h1
    exact ⟨y, hy, hy2⟩
  · intro a b hab p hp
    exact ⟨hp.1.trans hab, hp.2.trans hab⟩
  · intro p
    exact ⟨max p.natDegree (p.coeff 0).natDegree, le_max_left _ _, le_max_right _ _⟩
  · intro p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(p.coeff 0).coeff 0, ?_⟩
      have e1 := Polynomial.eq_C_of_natDegree_le_zero h1
      have e2 := Polynomial.eq_C_of_natDegree_le_zero h2
      rw [← e2, ← e1]
    · rintro ⟨c, rfl⟩
      change (Polynomial.C (Polynomial.C c)).natDegree ≤ 0 ∧
        ((Polynomial.C (Polynomial.C c) : Polynomial (Polynomial ℚ)).coeff 0).natDegree ≤ 0
      simp
  · intro i j x hx y hy
    refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hx.1 hy.1), ?_⟩
    rw [Polynomial.mul_coeff_zero]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hx.2 hy.2)
  · intro j
    refine ⟨Polynomial.X * Polynomial.C (Polynomial.X ^ (j + 1)), ?_, ⟨_, rfl⟩, ?_⟩
    · change (Polynomial.X * Polynomial.C (Polynomial.X ^ (j + 1)) :
          Polynomial (Polynomial ℚ)).natDegree ≤ 1 ∧
        ((Polynomial.X * Polynomial.C (Polynomial.X ^ (j + 1)) :
          Polynomial (Polynomial ℚ)).coeff 0).natDegree ≤ 1
      refine ⟨?_, ?_⟩
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp
      · simp
    · intro x hx hxm
      have hX : (Polynomial.X : Polynomial (Polynomial ℚ)) ≠ 0 := Polynomial.X_ne_zero
      have hx2 := mul_left_cancel₀ hX hxm
      have h2 : (x.coeff 0).natDegree ≤ j := hx.2
      rw [hx2, Polynomial.coeff_C_zero, Polynomial.natDegree_X_pow] at h2
      omega
