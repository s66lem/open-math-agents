import OMAStatements.S_mo_466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range ((↑) : ℤ → ℝ), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h => hne (by rw [h])
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  · intro x
    exact ⟨(round x : ℝ), ⟨round x, rfl⟩, abs_sub_round x⟩
