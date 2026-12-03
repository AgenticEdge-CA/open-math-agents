import OMAStatements.S_mo_231449
import Mathlib.GroupTheory.Perm.Cycle.Type

open Equiv

private theorem regularSwapSign {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    Perm.sign (Equiv.mulLeft (swap x y)) = (-1 : ℤˣ) ^ (n.factorial / 2) := by
  let s := Equiv.mulLeft (swap x y)
  have hs : s ^ 2 = 1 := by
    change Equiv.mulLeft (swap x y) ^ 2 = 1
    rw [Equiv.pow_mulLeft, pow_two, swap_mul_self, Equiv.mulLeft_one]
  have hfull : s.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro g
    apply Perm.mem_support.mpr
    change swap x y * g ≠ g
    exact fun h => hxy (swap_mul_eq_iff.mp h)
  have hcycles := Perm.cycleType_of_pow_prime_eq_one hs
  have hcount := s.sum_cycleType
  rw [hcycles, Multiset.sum_replicate, hfull, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at hcount
  simp only [nsmul_eq_mul, Nat.cast_id] at hcount
  have hhalf : s.cycleType.card = n.factorial / 2 := by omega
  change Perm.sign s = _
  rw [Perm.sign_of_cycleType', hcycles, Multiset.map_replicate, Multiset.prod_replicate, hhalf]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn g
    induction g using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (by decide : 0 < 4) hn
      have he : n.factorial / 2 = 2 * k := by omega
      simp [regularSwapSign hxy, ih, he, pow_mul]
  · rw [regularSwapSign (by decide)]
    decide
  · rw [regularSwapSign (by decide)]
    decide
