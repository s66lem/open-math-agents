import OMAStatements.S_mo_152578

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hchi i j
  constructor
  · rintro ⟨u, v, hadj, rfl, rfl⟩ h
    exact c.valid hadj (e.injective h)
  · intro hne
    by_contra hno
    push Not at hno
    let j' : Fin n := e.symm j
    have hij' : i ≠ j' := by
      intro h
      apply hne
      rw [h, Equiv.apply_symm_apply]
    have hno' : ∀ u v : V, G.Adj u v → c u = i → c v ≠ j' := by
      intro u v hadj hu hv
      exact hno u v hadj hu (by rw [hv, Equiv.apply_symm_apply])
    let c' : G.Coloring {k : Fin n // k ≠ j'} :=
      SimpleGraph.Coloring.mk
        (fun v => if h : c v = j' then ⟨i, hij'⟩ else ⟨c v, h⟩)
        (by
          intro u v hadj
          by_cases hu : c u = j' <;> by_cases hv : c v = j'
          · exact absurd (hu.trans hv.symm) (c.valid hadj)
          · simp only [hu, hv, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
            intro h
            exact hno' v u hadj.symm h.symm hu
          · simp only [hu, hv, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
            intro h
            exact hno' u v hadj h hv
          · simp only [hu, hv, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
            exact c.valid hadj)
    have hcard : Fintype.card {k : Fin n // k ≠ j'} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcol : G.Colorable (n - 1) :=
      ⟨G.recolorOfEquiv (Fintype.equivFinOfCardEq hcard) c'⟩
    have hle : G.chromaticNumber ≤ ((n - 1 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
    have hlt : ((n - 1 : ℕ) : ℕ∞) < (n : ℕ∞) := by
      exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero (by intro hn0; subst hn0; exact Fin.elim0 i)) one_pos
    exact not_lt_of_ge hchi (lt_of_le_of_lt hle hlt)
