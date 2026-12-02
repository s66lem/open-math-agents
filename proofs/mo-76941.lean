import OMAStatements.S_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hlast := h (n - 1) (by omega)
    have hmod : (n - 1 + 1) % n = 0 := by
      rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [hmod] at hlast
    omega
  · intro heven i hi
    by_cases h : i + 1 = n
    · rw [h, Nat.mod_self]
      omega
    · have hi' : i + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hi']
      omega
