import OMAStatements.S_mo_92869
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ transitive hc
  obtain ⟨c⟩ := hc
  have regular (v w : V) : G.degree w = G.degree v := by
    obtain ⟨e, rfl⟩ := transitive v w
    exact e.degree_eq v
  have size (v : V) : 2 * G.degree v + 1 = Fintype.card V := by
    have h := c.degree_eq v
    rw [G.degree_compl, regular v (c v)] at h
    have bound := G.degree_lt_card_verts v
    omega
  refine ⟨?_, size⟩
  by_cases empty : Fintype.card V = 0
  · exact Or.inl empty
  right
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero empty)
  have n := size v
  by_contra bad
  have oddDeg (w : V) : Odd (G.degree w) := by
    rw [regular v w]
    exact ⟨G.degree v / 2, by omega⟩
  have evenSize : Even (Fintype.card V) := by
    simpa [oddDeg] using G.even_card_odd_degree_vertices
  obtain ⟨k, hk⟩ := evenSize
  omega
