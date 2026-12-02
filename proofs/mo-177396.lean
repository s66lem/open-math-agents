import OMAStatements.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    push Not at h
    have hpos : 0 < ‖z‖ - 1 := by linarith
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (‖z‖ - 1) ≤ ‖z‖ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [mul_nonneg (mul_nonneg hk hpos.le) hpos.le]
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (‖z‖ - 1))
    have h1 : C < (n : ℝ) * (‖z‖ - 1) := (div_lt_iff₀ hpos).mp hn
    have h2 := hC n
    rw [norm_pow] at h2
    have h3 := hbern n
    linarith
  · intro hz
    refine ⟨1, fun n => ?_⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
