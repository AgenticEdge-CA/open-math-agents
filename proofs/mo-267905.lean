import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  have base : b + d ∈ A + A := Finset.add_mem_add hb hd
  have vertex {u v : ℤ} (hu : u ∈ A) (hv : v ∈ A) :
      (u + v) - (b + d) ∈ (A + A) - (A + A) :=
    Finset.sub_mem_sub (Finset.add_mem_add hu hv) base
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simpa using vertex hb hd
  · convert vertex ha hd using 1
    omega
  · convert vertex hb hc using 1
    omega
  · convert vertex ha hc using 1
    omega
