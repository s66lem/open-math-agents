import OMAStatements.S_mo_378415

open OMA.S_mo_378415

theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  refine ⟨by decide, ?_⟩
  intro n hn h
  interval_cases n <;> decide
