import OMAStatements.S_arxiv_2112_10140

open OMA.S_arxiv_2112_10140

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  let a : ℕ → V := Nat.rec v fun n x => step A α n x + b n
  have ha (n : ℕ) : a (n + 1) = step A α n (a n) + b n := rfl
  refine ⟨a, ⟨?_, rfl, ha⟩, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    obtain ⟨e, he⟩ := hnil
    have hstart : ∀ m : ℕ, N ≤ (N + m) * p := by
      intro m
      calc
        N ≤ N + m := by omega
        _ = (N + m) * 1 := by simp
        _ ≤ (N + m) * p := Nat.mul_le_mul_left _ hp
    have hperiod (q j : ℕ) : step A α (q * p + j) = step A α j := by
      simp [step, Nat.cast_add, Nat.cast_mul]
    have hblock (m j : ℕ) :
        a ((N + m) * p + j) = transition A α j (a ((N + m) * p)) := by
      induction j with
      | zero => simp [transition]
      | succ j ih =>
        rw [Nat.add_succ, ha, hN _ (by have := hstart m; omega), add_zero,
          hperiod, ih, transition]
        rfl
    have hblocks (m : ℕ) :
        a ((N + m) * p) = ((transition A α p) ^ m) (a (N * p)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          a ((N + (m + 1)) * p) = a ((N + m) * p + p) := by
            rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
          _ = transition A α p (a ((N + m) * p)) := hblock m p
          _ = ((transition A α p) ^ (m + 1)) (a (N * p)) := by
            rw [ih, pow_succ']
            rfl
    let cutoff := (N + e) * p
    have hzero : a cutoff = 0 := by
      change a ((N + e) * p) = 0
      rw [hblocks, he]
      rfl
    have htail (j : ℕ) : a (cutoff + j) = 0 := by
      induction j with
      | zero => exact hzero
      | succ j ih =>
        have hle : N ≤ cutoff := hstart e
        rw [Nat.add_succ, ha, hN _ (by omega), ih, map_zero, add_zero]
    refine ⟨cutoff, fun n hn => ?_⟩
    have hn' : cutoff + (n - cutoff) = n := by omega
    rw [← hn']
    exact htail _
  · intro c hc
    funext n
    induction n with
    | zero => exact hc.2.1
    | succ n ih => rw [hc.2.2, ha, ih]
