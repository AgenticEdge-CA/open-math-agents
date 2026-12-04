import OMAStatements.S_mo_427492

open OMA.S_mo_427492

private theorem shortest_attains {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    Attains w x (shortest w x) := by
  classical
  unfold shortest
  exact Nat.find_spec (exists_cost w x)

private theorem shortest_le_cost {d : ℕ} (w : Lattice d → ℕ) (v : List (Lattice d)) :
    shortest w v.sum ≤ Cost w v := by
  classical
  unfold shortest
  exact Nat.find_min' (exists_cost w v.sum) ⟨v, rfl, rfl⟩

private theorem shortest_le_weight {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    shortest w x ≤ w x := by
  simpa [Cost] using shortest_le_cost w [x]

private theorem negate_attains {d : ℕ} {w : Lattice d → ℕ}
    (hw : ∀ x, w (-x) = w x) {x : Lattice d} {n : ℕ}
    (h : Attains w x n) : Attains w (-x) n := by
  obtain ⟨v, rfl, rfl⟩ := h
  refine ⟨v.map (fun y => -y), ?_, ?_⟩
  · induction v with
    | nil => simp
    | cons y v ih => simp [ih, add_comm]
  · induction v with
    | nil => rfl
    | cons y v ih =>
      change w (-y) + Cost w (v.map (fun z => -z)) = w y + Cost w v
      rw [hw, ih]

private theorem shortest_is_length {d : ℕ} (w : Lattice d → ℕ)
    (hw : ∀ x, w (-x) = w x) : IsLength (shortest w) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_zero_of_le_zero
    simpa [Cost] using shortest_le_cost w []
  · have le_neg (x : Lattice d) : shortest w (-x) ≤ shortest w x := by
      obtain ⟨v, hv, hc⟩ := negate_attains hw (shortest_attains w x)
      rw [← hv, ← hc]
      exact shortest_le_cost w v
    intro x
    exact le_antisymm (le_neg x) (by simpa using le_neg (-x))
  · intro x y
    obtain ⟨u, rfl, hu⟩ := shortest_attains w x
    obtain ⟨v, rfl, hv⟩ := shortest_attains w y
    rw [← hu, ← hv, ← List.sum_append]
    simpa [Cost] using shortest_le_cost w (u ++ v)

private theorem length_eq_shortest {d : ℕ} {ℓ : Lattice d → ℕ}
    (h : IsLength ℓ) : ℓ = shortest ℓ := by
  have lower_bound (v : List (Lattice d)) : ℓ v.sum ≤ Cost ℓ v := by
    induction v with
    | nil => simpa [Cost] using h.1.le
    | cons y v ih =>
      exact (h.2.2 y v.sum).trans (Nat.add_le_add_left ih (ℓ y))
  funext x
  obtain ⟨v, hv, hc⟩ := shortest_attains ℓ x
  apply le_antisymm _ (shortest_le_weight ℓ x)
  calc
    ℓ x = ℓ v.sum := congrArg ℓ hv.symm
    _ ≤ Cost ℓ v := lower_bound v
    _ = shortest ℓ x := hc

private theorem proper_sublevel {d : ℕ} {ℓ : Lattice d → ℕ}
    (h : Proper ℓ) (n : ℕ) : {x | ℓ x ≤ n}.Finite := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    refine (ih.union (h (n + 1))).subset ?_
    intro x hx
    change ℓ x ≤ n + 1 at hx
    change ℓ x ≤ n ∨ ℓ x = n + 1
    omega

private theorem positive_of_proper {d : ℕ} {w : Lattice d → ℕ}
    (hL : IsLength (shortest w)) (hp : Proper (shortest w))
    (x : Lattice d) (hx : x ≠ 0) : 0 < w x := by
  by_contra! hz
  have hzero : shortest w x = 0 :=
    Nat.eq_zero_of_le_zero ((shortest_le_weight w x).trans hz)
  have hmultiples (n : ℕ) : shortest w (n • x) = 0 := by
    induction n with
    | zero => simpa using hL.1
    | succ n ih =>
      rw [succ_nsmul]
      apply Nat.eq_zero_of_le_zero
      exact (hL.2.2 (n • x) x).trans (by rw [ih, hzero])
  have hcoord : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hinj : Function.Injective (fun n : ℕ => n • x) := by
    intro a b hab
    have heq : (a : ℤ) * x i = (b : ℤ) * x i := by
      exact congrFun hab i
    have hcast : (a : ℤ) = b := mul_right_cancel₀ hi heq
    exact_mod_cast hcast
  exact (Set.infinite_range_of_injective hinj) ((hp 0).subset (by
    rintro _ ⟨n, rfl⟩
    exact hmultiples n))

private theorem split_nonzero {d : ℕ} (w : Lattice d → ℕ) (v : List (Lattice d)) :
    v.sum = 0 ∨ ∃ y : Lattice d, ∃ u : List (Lattice d),
      y ≠ 0 ∧ v.sum = y + u.sum ∧ Cost w v = w y + Cost w u := by
  induction v with
  | nil => exact Or.inl rfl
  | cons y v ih =>
    by_cases hy : y = 0
    · subst y
      rcases ih with h | ⟨z, u, hz, hs, hc⟩
      · exact Or.inl (by simpa using h)
      · refine Or.inr ⟨z, 0 :: u, hz, by simpa using hs, ?_⟩
        change w 0 + Cost w v = w z + (w 0 + Cost w u)
        omega
    · exact Or.inr ⟨y, v, hy, rfl, rfl⟩

private theorem finite_shortest_sublevel {d : ℕ} {w : Lattice d → ℕ}
    (hpos : ∀ x ≠ 0, 0 < w x)
    (hfinite : ∀ n, {x | w x ≤ n}.Finite) (n : ℕ) :
    {x | shortest w x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (0 : Lattice d)).subset ?_
    intro x hx
    change shortest w x ≤ 0 at hx
    obtain ⟨v, hv, hc⟩ := shortest_attains w x
    rcases split_nonzero w v with hz | ⟨y, u, hy, _, hcost⟩
    · simpa only [Set.mem_singleton_iff, ← hv] using hz
    · have hp := hpos y hy
      omega
  | succ n ih =>
    let addPair : Lattice d × Lattice d → Lattice d := fun p => p.1 + p.2
    refine ((Set.finite_singleton (0 : Lattice d)).union
      (((hfinite (n + 1)).prod ih).image addPair)).subset ?_
    intro x hx
    change shortest w x ≤ n + 1 at hx
    obtain ⟨v, hv, hc⟩ := shortest_attains w x
    rcases split_nonzero w v with hz | ⟨y, u, hy, hs, hcost⟩
    · exact Or.inl (by simpa only [Set.mem_singleton_iff, ← hv] using hz)
    · have hp := hpos y hy
      refine Or.inr ⟨(y, u.sum), ⟨?_, ?_⟩, hs.symm.trans hv⟩
      · change w y ≤ n + 1
        omega
      · change shortest w u.sum ≤ n
        exact (shortest_le_cost w u).trans (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  constructor
  · intro ℓ
    constructor
    · intro h
      exact ⟨ℓ, h.2.1, length_eq_shortest h⟩
    · rintro ⟨w, hw, rfl⟩
      exact shortest_is_length w hw
  · intro w hw
    constructor
    · intro hp
      refine ⟨positive_of_proper (shortest_is_length w hw) hp, fun n => ?_⟩
      exact (proper_sublevel hp n).subset (fun x hx => (shortest_le_weight w x).trans hx)
    · rintro ⟨hpos, hfinite⟩ n
      exact (finite_shortest_sublevel hpos hfinite n).subset
        (fun x hx => le_of_eq (show shortest w x = n from hx))
