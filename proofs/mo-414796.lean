import OMAStatements.S_mo_414796

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  have hden : 0 < Real.log (2 * 23 * 9 * 109 * 1 : ℝ) := Real.log_pos (by norm_num)
  have hden' := hden
  norm_num at hden'
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    have h1 : (2 * 23 * 9 * 109 * 1 : ℝ) ^ (177 : ℕ) < ((23 : ℝ) ^ 5) ^ (121 : ℕ) := by norm_num
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow (2 * 23 * 9 * 109 * 1) 177, Real.log_pow ((23 : ℝ) ^ 5) 121] at h2
    norm_num at h2 ⊢
    linarith only [h2, hden']
  · rw [div_lt_iff₀ hden]
    have h3 : ((23 : ℝ) ^ 5) ^ (175 : ℕ) < (2 * 23 * 9 * 109 * 1 : ℝ) ^ (256 : ℕ) := by norm_num
    have h4 := Real.log_lt_log (by positivity) h3
    rw [Real.log_pow ((23 : ℝ) ^ 5) 175, Real.log_pow (2 * 23 * 9 * 109 * 1) 256] at h4
    norm_num at h4 ⊢
    linarith only [h4, hden']
