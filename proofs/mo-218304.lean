import OMAStatements.S_mo_218304

theorem OMA.solution : type_of% @OMA.S_mo_218304.main := by
  intro p _ F a h
  simp only [Polynomial.aeval_def, Algebra.id.map_eq_id, Polynomial.eval₂_id] at h ⊢
  obtain ⟨z, hz1, hz2, _, _⟩ := hensels_lemma h
  exact ⟨z, hz1, hz2⟩
