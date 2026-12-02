import OMAStatements.S_mo_470850

theorem OMA.solution : type_of% @OMA.S_mo_470850.main := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map
    (fun i => OMA.S_mo_470850.A (i + 1)) = _
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  norm_num [OMA.S_mo_470850.A, OMA.S_mo_470850.s, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial_succ, Nat.factorial_zero]
