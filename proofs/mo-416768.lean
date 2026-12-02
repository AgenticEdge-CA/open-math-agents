import OMAStatements.S_mo_416768

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416768.main) := by
  rintro ⟨G, A, instG, instA, _, hpure, u, hfull⟩
  obtain ⟨φ, _, _⟩ := hfull ℂ (1 : G →* unitary ℂ)
  exact hpure.1 ⟨φ⟩
