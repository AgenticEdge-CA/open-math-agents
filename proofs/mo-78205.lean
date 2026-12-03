import OMAStatements.S_mo_78205

open scoped BigOperators
open OMA.S_mo_78205

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  classical
  intro n x u _ hxnorm
  have expand (a c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
      (∑ j, a j * (axis x i j - c j) ^ 2) =
        a i * x i ^ 2 + 2 * (-(a i * c i)) * x i + ∑ j, a j * c j ^ 2 := by
    calc
      _ = ∑ j, ((if i = j then a j * x i ^ 2 + 2 * (-(a j * c j)) * x i else 0)
          + a j * c j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j
        · subst j
          simp [axis]
          ring
        · have h' : j ≠ i := Ne.symm h
          simp [axis, h, h']
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
  constructor
  · rintro ⟨a, c, t, r, _, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha, ?_⟩
    intro i
    obtain ⟨ht, hr, hn⟩ := h i
    refine ⟨ht, ?_, ?_⟩
    · rw [expand] at hr
      linarith only [hr]
    · intro j
      rw [← hn j]
      ring
  · rintro ⟨a, b, t, s, ha, h⟩
    let c : Fin (n + 1) → ℝ := fun j => -b j / a j
    have hc (j : Fin (n + 1)) : -(a j * c j) = b j := by
      dsimp [c]
      field_simp [ne_of_gt (ha j)]
    have hlevel (i : Fin (n + 1)) :
        (∑ j, a j * (axis x i j - c j) ^ 2) = s + ∑ j, a j * c j ^ 2 := by
      rw [expand, hc, (h i).2.1]
    have hnormal (i j : Fin (n + 1)) :
        a j * (axis x i j - c j) = t i * u i j := by
      calc
        _ = a j * axis x i j + -(a j * c j) := by ring
        _ = _ := by rw [hc, (h i).2.2 j]
    refine ⟨a, c, t, s + ∑ j, a j * c j ^ 2, ?_, ha, ?_⟩
    · let i : Fin (n + 1) := 0
      rw [← hlevel i]
      have hu : ∃ j, u i j ≠ 0 := by
        by_contra! hoch
        simpa [hoch] using hxnorm i
      obtain ⟨j, hj⟩ := hu
      have hd : axis x i j - c j ≠ 0 := by
        intro hz
        have hz' := hnormal i j
        rw [hz, mul_zero] at hz'
        exact (mul_ne_zero (ne_of_gt (h i).1) hj) hz'.symm
      exact Finset.sum_pos' (fun k _ => mul_nonneg (ha k).le (sq_nonneg _))
        ⟨j, Finset.mem_univ j, mul_pos (ha j) (sq_pos_of_ne_zero hd)⟩
    · exact fun i => ⟨(h i).1, hlevel i, hnormal i⟩
