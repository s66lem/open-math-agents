import OMAStatements.S_mo_299522

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E hdiag hsym
  by_cases h : E 0 1 = true ∧ E 1 2 = true ∧ E 2 0 = true
  · right
    intro i
    have h10 : E 1 0 = true := by rw [hsym]; exact h.1
    have h21 : E 2 1 = true := by rw [hsym]; exact h.2.1
    have h02 : E 0 2 = true := by rw [hsym]; exact h.2.2
    have hE : E = fun a b => decide (a ≠ b) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hdiag, h.1, h.2.1, h.2.2, h10, h21, h02]
    rw [hE]
    fin_cases i <;> decide
  · left
    intro i
    unfold OMA.S_mo_299522.triangles
    have h10 := hsym 1 0
    have h21 := hsym 2 1
    have h02 := hsym 0 2
    have hcard : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun jk =>
        i ≠ jk.1 ∧ i ≠ jk.2 ∧ jk.1 ≠ jk.2 ∧
          E i jk.1 = true ∧ E jk.1 jk.2 = true ∧ E jk.2 i = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨j, k⟩ _ ⟨hij, hik, hjk, h1, h2, h3⟩
      apply h
      clear hsym hdiag
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rw [hcard]
    rfl
