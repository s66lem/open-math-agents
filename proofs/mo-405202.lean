import OMAStatements.S_mo_405202

theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hFn, hFi⟩ := hF x hx
  obtain ⟨hGn, hGi⟩ := hG x hx
  constructor
  · have hsq : ‖-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, hFn, hGn, hx]
      simp only [mul_one, one_pow, sq_abs]
      ring
    nlinarith [norm_nonneg (-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x)]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hFi, hGi]
    ring
