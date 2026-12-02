import OMAStatements.S_mo_380144

theorem OMA.solution : type_of% @OMA.S_mo_380144.main := by
  intro α f hf
  let S : Set α := {a | ∃ T : Set α, f T = a ∧ a ∉ T}
  have h : f S ∈ S ↔ f S ∉ S := by
    constructor
    · rintro ⟨T, hT, hnT⟩
      have hTS : T = S := hf hT
      rwa [hTS] at hnT
    · intro hnS
      exact ⟨S, rfl, hnS⟩
  tauto
