import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs11 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg 11),
      Real.sq_sqrt (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1s : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
      have hsq : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linear_combination hs2
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
      linear_combination 4 * hs2
    have hnum : 9 * (1 - 2 * Real.sqrt 2) ^ 2 = 81 - 36 * Real.sqrt 2 := by
      linear_combination 36 * hs2
    have hden : 17 + 12 * Real.sqrt 2 ≠ 0 := by linarith
    have hu : 9 * (1 - 2 * Real.sqrt 2) ^ 2 / (1 + Real.sqrt 2) ^ 4 =
        2241 - 1584 * Real.sqrt 2 := by
      rw [h1s, hnum, div_eq_iff hden]
      linear_combination 19008 * hs2
    rw [hu]
    linear_combination 2509056 * hs2
  ·
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
    field_simp
    linear_combination (32 * 9 - 48 * 12 + 9 * 16) * hs2
  · linear_combination 9 * hs3
  · linear_combination 4 * hs7
  · linear_combination 81 * hs11
