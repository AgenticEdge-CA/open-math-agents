import OMAStatements.S_mo_232871

open OMA.S_mo_232871

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  have diagonal (x : G) : shear G (x, x) = (x, x) := by
    change (x + x - x, x) = (x, x)
    simp
  refine ⟨?_, diagonal, ?_, ?_⟩
  · intro p q
    apply Prod.ext
    · change
        (p.1 + q.1) + (p.1 + q.1) - (p.2 + q.2) =
          (p.1 + p.1 - p.2) + (q.1 + q.1 - q.2)
      abel
    · rfl
  · intro f h
    have atZero := congrArg Prod.fst (congrFun h (0, 0))
    have atU := congrArg Prod.fst (congrFun h (0, u))
    change (0 : G) + 0 - 0 = f 0 at atZero
    change (0 : G) + 0 - u = f 0 at atU
    have hzero : u = 0 := by
      simpa using atU.trans atZero.symm
    exact hu (by simp [hzero])
  · intro f h
    have atZero := congrArg Prod.fst (congrFun h (0, 0))
    have atU := congrArg Prod.fst (congrFun h (u, 0))
    change (0 : G) + 0 - 0 = f 0 at atZero
    change u + u - 0 = f 0 at atU
    exact hu (by simpa using atU.trans atZero.symm)
