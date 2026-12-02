import OMAStatements.S_mo_352521

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hc
  rintro ⟨v, hv⟩ h
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  exact SimpleGraph.not_reachable_of_left_degree_zero hw.symm hv (h.preconnected v w)
