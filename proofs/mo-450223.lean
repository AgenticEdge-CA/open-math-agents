import OMAStatements.S_mo_450223
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination

-- Problem: How many elliptic curves over a finite field have a square discriminant?
-- Upstream: formal-conjectures statements/mo-450223.lean:0 (declaration OMA.S_mo_450223.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hcard
  classical
  have hdvd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hu3 : (u : F) ^ 3 = 1 := by
    simpa [hu] using congrArg Units.val (pow_orderOf_eq_one u)
  have hu1 : (u : F) ≠ 1 := by
    intro h1
    have : u = 1 := Units.ext h1
    rw [this, orderOf_one] at hu
    omega
  have hpoly : (u : F) ^ 2 + (u : F) + 1 = 0 := by
    have hfac : ((u : F) - 1) * ((u : F) ^ 2 + (u : F) + 1) = 0 := by
      linear_combination hu3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
  refine ⟨12 * (2 * (u : F) + 1), ?_⟩
  linear_combination -576 * hpoly
