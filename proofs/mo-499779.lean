import OMAStatements.S_mo_499779

theorem OMA.solution : type_of% @OMA.S_mo_499779.main := by
  refine ⟨by norm_num, ?_⟩
  intro p hp h
  rcases h with h | h
  · right
    exact (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one
  · left
    exact (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one
