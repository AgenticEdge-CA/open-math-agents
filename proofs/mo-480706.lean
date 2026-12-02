import OMAStatements.S_mo_480706

-- Problem: How many maximal length snakes are there?
-- Upstream: formal-conjectures statements/mo-480706.lean:0 (declaration OMA.S_mo_480706.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

private def ValidPaths {V : Type} (adj : V → V → Prop) (dest : V) (k : ℕ) (u : V)
    (S : Finset V) : Type :=
  {l : List V //
    l.length = k ∧
    l.Nodup ∧
    (∀ x ∈ l, x ∈ S) ∧
    (u :: l).IsChain adj ∧
    (u :: l).getLastD u = dest}

private theorem getLastD_cons_cons {α : Type} (u v d : α) (l : List α) :
    (u :: v :: l).getLastD d = (v :: l).getLastD v := by
  cases l <;> rfl

private def validPathsStepEquiv {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    ValidPaths adj dest (k + 1) u S ≃
      Σ v : S.filter (adj u), ValidPaths adj dest k v.1 (S.erase v.1) where
  toFun p :=
    match p with
    | ⟨[], hlen, _, _, _, _⟩ => absurd hlen (by simp)
    | ⟨v :: l', hlen, hnodup, hmem, hchain, hlast⟩ =>
      let hnodup' := List.nodup_cons.mp hnodup
      ⟨⟨v, Finset.mem_filter.mpr ⟨hmem v List.mem_cons_self, hchain.rel_head? (by simp)⟩⟩,
       ⟨l', Nat.succ.inj hlen, hnodup'.2,
        fun x hx => Finset.mem_erase.mpr
          ⟨fun hxv => hnodup'.1 (by subst hxv; exact hx), hmem x (List.mem_cons_of_mem v hx)⟩,
        hchain.tail, (getLastD_cons_cons u v u l').symm.trans hlast⟩⟩
  invFun q :=
    ⟨q.1.1 :: q.2.1,
      by simp [q.2.2.1],
      List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (q.2.2.2.2.1 q.1.1 h)).1 rfl, q.2.2.2.1⟩,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (Finset.mem_filter.mp q.1.2).1
        · exact (Finset.mem_erase.mp (q.2.2.2.2.1 x hx')).2,
      List.IsChain.cons q.2.2.2.2.2.1
        (fun y hy => by simp at hy; subst hy; exact (Finset.mem_filter.mp q.1.2).2),
      (getLastD_cons_cons u q.1.1 u q.2.1).trans q.2.2.2.2.2.2⟩
  left_inv p := by
    rcases p with ⟨l, hlen, hnodup, hmem, hchain, hlast⟩
    cases l with
    | nil => simp at hlen
    | cons v l' => rfl
  right_inv q := by
    rcases q with ⟨⟨v, hv⟩, ⟨l', h1, h2, h3, h4, h5⟩⟩
    rfl

private theorem validPaths_finite {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) :
    ∀ (k : ℕ) (u : V) (S : Finset V), Finite (ValidPaths adj dest k u S)
  | 0, u, S => by
    have : Subsingleton (ValidPaths adj dest 0 u S) :=
      ⟨fun a b => by
        rcases a with ⟨la, ha, _⟩
        rcases b with ⟨lb, hb, _⟩
        have hla : la = [] := List.length_eq_zero_iff.mp ha
        have hlb : lb = [] := List.length_eq_zero_iff.mp hb
        subst hla; subst hlb; rfl⟩
    infer_instance
  | k + 1, u, S => by
    have : ∀ v : S.filter (adj u), Finite (ValidPaths adj dest k v.1 (S.erase v.1)) :=
      fun v => validPaths_finite adj dest k v.1 (S.erase v.1)
    exact Finite.of_equiv _ (validPathsStepEquiv adj dest k u S).symm

private theorem validPaths_card {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) :
    ∀ (k : ℕ) (u : V) (S : Finset V),
      Nat.card (ValidPaths adj dest k u S) = OMA.S_mo_480706.continuations adj dest k u S
  | 0, u, S => by
    simp only [OMA.S_mo_480706.continuations]
    by_cases h : u = dest
    · subst h
      rw [if_pos rfl]
      have : Nonempty (ValidPaths adj u 0 u S) :=
        ⟨⟨[], rfl, List.nodup_nil, fun _ hx => by simp at hx, by simp, rfl⟩⟩
      have : Subsingleton (ValidPaths adj u 0 u S) :=
        ⟨fun a b => by
          rcases a with ⟨la, ha, _⟩
          rcases b with ⟨lb, hb, _⟩
          have hla : la = [] := List.length_eq_zero_iff.mp ha
          have hlb : lb = [] := List.length_eq_zero_iff.mp hb
          subst hla; subst hlb; rfl⟩
      exact Nat.card_unique
    · rw [if_neg h]
      have : IsEmpty (ValidPaths adj dest 0 u S) :=
        ⟨fun a => by
          rcases a with ⟨la, ha, _, _, _, hlast⟩
          have hla : la = [] := List.length_eq_zero_iff.mp ha
          subst hla
          exact h (by simpa using hlast)⟩
      exact Nat.card_of_isEmpty
  | k + 1, u, S => by
    simp only [OMA.S_mo_480706.continuations]
    have : ∀ v : S.filter (adj u), Finite (ValidPaths adj dest k v.1 (S.erase v.1)) :=
      fun v => validPaths_finite adj dest k v.1 (S.erase v.1)
    rw [Nat.card_congr (validPathsStepEquiv adj dest k u S), Nat.card_sigma]
    rw [Finset.sum_coe_sort (S.filter (adj u))
      (fun v => Nat.card (ValidPaths adj dest k v (S.erase v)))]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact validPaths_card adj dest k v (S.erase v)

theorem OMA.solution : type_of% @OMA.S_mo_480706.main := by
  intro n _
  let inst : DecidableRel (@OMA.S_mo_480706.latticeAdj (n + 1)) :=
    fun u v => inferInstanceAs (Decidable (_ = 1))
  have e : OMA.S_mo_480706.CornerPaths n ≃
      ValidPaths OMA.S_mo_480706.latticeAdj (Fin.last n, Fin.last n)
        ((n + 1) ^ 2 - 1) (0, 0) (Finset.univ.erase (0, 0)) :=
    { toFun := fun p =>
        ⟨p.1, p.2.1, (List.nodup_cons.mp p.2.2.1).2,
          fun x hx => Finset.mem_erase.mpr
            ⟨fun h => (List.nodup_cons.mp p.2.2.1).1 (by subst h; exact hx), Finset.mem_univ x⟩,
          p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun q =>
        ⟨q.1, q.2.1,
          List.nodup_cons.mpr
            ⟨fun h => (Finset.mem_erase.mp (q.2.2.2.1 (0, 0) h)).1 rfl, q.2.2.1⟩,
          q.2.2.2.2.1, q.2.2.2.2.2⟩
      left_inv := fun p => by rcases p with ⟨_, _⟩; rfl
      right_inv := fun q => by rcases q with ⟨_, _⟩; rfl }
  rw [Nat.card_congr e]
  exact @validPaths_card _ _ OMA.S_mo_480706.latticeAdj inst (Fin.last n, Fin.last n)
    ((n + 1) ^ 2 - 1) (0, 0) (Finset.univ.erase (0, 0))
