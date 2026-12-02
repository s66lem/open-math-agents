import OMAStatements.S_mo_456764

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hlo hhi a
  interval_cases k
  · have hfinite : ∀ x : ZMod 12, x^2 * (x^2-1) = 0 := by decide +kernel
    have hd : (12 : ℤ) ∣ a^2 * (a^2-1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
      push_cast
      exact hfinite a
    obtain ⟨m, hm⟩ := hd
    have hmq : (a : ℚ)^2 * ((a : ℚ)^2-1) = 12 * (m : ℚ) := by exact_mod_cast hm
    refine ⟨m, ?_⟩
    change (a : ℚ)^2 * ((a : ℚ)^2-1) * bernoulli 2 / (2 * ((1 : ℕ) : ℚ)) = (m : ℚ)
    rw [hmq, bernoulli_two]
    norm_num <;> ring
  · have hfinite : ∀ x : ZMod 120, x^3 * (x^4-1) = 0 := by decide +kernel
    have hd : (120 : ℤ) ∣ a^3 * (a^4-1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 120).mp
      push_cast
      exact hfinite a
    obtain ⟨m, hm⟩ := hd
    have hmq : (a : ℚ)^3 * ((a : ℚ)^4-1) = 120 * (m : ℚ) := by exact_mod_cast hm
    have hB : bernoulli 4 = -1 / 30 := by norm_num [bernoulli]
    refine ⟨-m, ?_⟩
    change (a : ℚ)^3 * ((a : ℚ)^4-1) * bernoulli 4 / (2 * ((2 : ℕ) : ℚ)) = ((-m : ℤ) : ℚ)
    rw [hmq, hB, Int.cast_neg]
    norm_num <;> ring
