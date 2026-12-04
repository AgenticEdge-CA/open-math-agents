import OMAStatements.S_mo_347262

open OMA.S_mo_347262

private theorem balanced_eq_zero {M : ℕ} {x : Triple}
    (hx : Balanced M x) (h : x.2.2 = 0) : x = 0 := by
  rcases x with ⟨a, b, c⟩
  change c = 0 at h
  subst c
  change a + b = M * 0 at hx
  simp at hx
  obtain ⟨rfl, rfl⟩ := hx
  rfl

private theorem atom_third_eq_one {M : ℕ} {x : Triple} (hx : Atom M x) :
    x.2.2 = 1 := by
  rcases hx with ⟨hbal, hne, hatom⟩
  rcases x with ⟨a, b, c⟩
  change a + b = M * c at hbal
  change c = 1
  have hc : c ≠ 0 := fun h => hne (balanced_eq_zero hbal h)
  by_contra hnot
  have hc' : 1 < c := by omega
  let i := min a M
  have hsplit : M * c = M * (c - 1) + M := by
    calc
      M * c = M * (c - 1 + 1) := by exact congrArg (M * ·) (by omega)
      _ = M * (c - 1) + M := by rw [Nat.mul_add, Nat.mul_one]
  have hi : i ≤ a := min_le_left _ _
  have hj : i ≤ M := min_le_right _ _
  have hk : M - i ≤ b := by
    dsimp [i]
    omega
  let u : Triple := (i, M - i, 1)
  let v : Triple := (a - i, b - (M - i), c - 1)
  have hu : Balanced M u := by
    change i + (M - i) = M * 1
    omega
  have hv : Balanced M v := by
    change (a - i) + (b - (M - i)) = M * (c - 1)
    omega
  have huv : u + v = (a, b, c) := by
    change (i + (a - i), M - i + (b - (M - i)), 1 + (c - 1)) = (a, b, c)
    rw [show i + (a - i) = a by omega,
      show M - i + (b - (M - i)) = b by omega, show 1 + (c - 1) = c by omega]
  rcases hatom u v hu hv huv with he | he
  · have h := congrArg (fun t : Triple => t.2.2) he
    change 1 = 0 at h
    omega
  · have h := congrArg (fun t : Triple => t.2.2) he
    change c - 1 = 0 at h
    omega

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  constructor
  · intro x
    constructor
    · intro hx
      have hc := atom_third_eq_one hx
      have hb := hx.1
      rcases x with ⟨a, b, c⟩
      change c = 1 at hc
      subst c
      change a + b = M * 1 at hb
      simp only [Nat.mul_one] at hb
      apply Finset.mem_image.mpr
      exact ⟨a, Finset.mem_range.mpr (by omega), by
        rw [show M - a = b by omega]⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' := Finset.mem_range.mp hi
      refine ⟨?_, ?_, ?_⟩
      · change i + (M - i) = M * 1
        omega
      · intro h
        have h' := congrArg (fun t : Triple => t.2.2) h
        change 1 = 0 at h'
        omega
      · intro u v hu hv h
        have hc := congrArg (fun t : Triple => t.2.2) h
        change u.2.2 + v.2.2 = 1 at hc
        by_cases hz : u.2.2 = 0
        · exact Or.inl (balanced_eq_zero hu hz)
        · exact Or.inr (balanced_eq_zero hv (by omega))
  · unfold generators
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    exact congrArg (fun t : Triple => t.1) h
