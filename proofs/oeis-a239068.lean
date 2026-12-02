import OMAStatements.S_oeis_a239068

open OMA.S_oeis_a239068

theorem OMA.solution : type_of% @OMA.S_oeis_a239068.main := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
  all_goals
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    interval_cases k <;> decide
