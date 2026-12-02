import OMAStatements.S_mo_484571
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

private def powerSum (m p : ℕ) : ZMod m :=
  ∑ n ∈ Finset.Icc 1 24, ((n : ℕ) : ZMod m) ^ (2 * p)

-- A period for the squares gives a period for every positive power of them.
private theorem powerSum_reduce {m d p : ℕ} (hp : 0 < p)
    (hperiod : ∀ n : Fin 25,
      ((n.val : ℕ) : ZMod m) ^ (2 * (d + 1)) = (n.val : ZMod m) ^ 2) :
    powerSum m p = powerSum m ((p - 1) % d + 1) := by
  unfold powerSum
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < 25 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2
  let x : ZMod m := (n : ZMod m) ^ 2
  have hx : x ^ (d + 1) = x := by
    rw [show x = (n : ZMod m) ^ 2 from rfl, ← pow_mul]
    exact hperiod ⟨n, hn'⟩
  have hrepeat (q : ℕ) : x ^ (d * q + 1) = x := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show d * q + d + 1 = d + (d * q + 1) by omega,
        pow_add, ih, ← pow_succ, hx]
  rw [pow_mul, pow_mul]
  change x ^ p = x ^ ((p - 1) % d + 1)
  have hsplit : p = (p - 1) % d + (d * ((p - 1) / d) + 1) := by
    have h := Nat.mod_add_div (p - 1) d
    omega
  conv_lhs => rw [hsplit, pow_add, hrepeat]
  rw [pow_succ]

private theorem dvd_of_powerSum_zero {m p : ℕ} (h : powerSum m p = 0) :
    m ∣ ∑ n ∈ Finset.Icc 1 24, (n : ℕ) ^ (2 * p) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [powerSum, Nat.cast_sum, Nat.cast_pow] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  constructor
  · decide
  intro p hprime hp
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hprime.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases hprime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hz4 : powerSum 4 p = 0 := by
    rw [powerSum_reduce (d := 1) (by omega : 0 < p) (by decide)]
    simp only [Nat.mod_one, Nat.zero_add]
    decide
  have hz25 : powerSum 25 p = 0 := by
    rw [powerSum_reduce (d := 10) (by omega : 0 < p) (by decide)]
    have htable : ∀ r : Fin 10, (r.val + 1) % 2 = 1 → powerSum 25 (r.val + 1) = 0 := by
      decide
    apply htable ⟨(p - 1) % 10, Nat.mod_lt _ (by decide)⟩
    change ((p - 1) % 10 + 1) % 2 = 1
    omega
  have hz49 : powerSum 49 p = 0 := by
    rw [powerSum_reduce (d := 21) (by omega : 0 < p) (by decide)]
    have htable : ∀ r : Fin 21, (r.val + 1) % 3 ≠ 0 → powerSum 49 (r.val + 1) = 0 := by
      decide
    apply htable ⟨(p - 1) % 21, Nat.mod_lt _ (by decide)⟩
    change ((p - 1) % 21 + 1) % 3 ≠ 0
    omega
  exact Nat.lcm_dvd (Nat.lcm_dvd (dvd_of_powerSum_zero hz4) (dvd_of_powerSum_zero hz25))
    (dvd_of_powerSum_zero hz49)
