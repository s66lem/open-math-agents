import OMAStatements.S_arxiv_2509_06152

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  constructor
  · intro s
    have hdup := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring] at hdup
    have h2pi : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := Real.pi)
        (by norm_num) (le_of_lt Real.pi_pos) (-s)
      simpa using h
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    calc (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2)
        = (Real.pi : ℂ) ^ (-s) * (Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2)) := by ring
      _ = (Real.pi : ℂ) ^ (-s) * (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt Real.pi : ℂ)) := by
          rw [hdup]
      _ = 2 * (Real.sqrt Real.pi : ℂ) * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s := by
          rw [h2pow]; ring
      _ = 2 * (Real.sqrt Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s := by
          rw [← h2pi]
  · have href := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at href
    rw [mul_comm, href]
    ring
