import OMAStatements.S_mo_496151

theorem OMA.solution : type_of% @OMA.S_mo_496151.main := by
  intro α f hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := by
    constructor
    · intro h1
      have h2 : a ∈ {x | x ∉ f x} := ha ▸ h1
      exact h2
    · intro h1
      have h2 : a ∈ {x | x ∉ f x} := h1
      exact ha.symm ▸ h2
  tauto
