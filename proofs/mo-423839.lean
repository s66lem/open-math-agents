import OMAStatements.S_mo_423839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    (1, 0, -2) (by norm_num)
  have hf := congrArg Prod.fst hab
  change (1 : ℤ) = a * (-2) + b * 0 at hf
  omega
