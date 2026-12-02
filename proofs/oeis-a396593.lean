import OMAStatements.S_oeis_a396593

theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro h
  constructor
  · intro k hk
    by_cases h0 : OMA.S_oeis_a396593.diff k 1 = 0
    · exact Or.inl h0
    · right
      have h1 := h k hk
      have h2 := h (k + 1) (by omega)
      rw [OMA.S_oeis_a396593.diff] at h2
      simp only [Nat.zero_add, h1] at h2
      omega
  · intro k n ha hb
    rw [OMA.S_oeis_a396593.diff]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
