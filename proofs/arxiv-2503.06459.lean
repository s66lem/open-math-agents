import OMAStatements.S_arxiv_2503_06459

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  have hexp_lt : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-z) := by linarith
  have hlt1 : 1 - Real.exp (-z) < 1 := by linarith [Real.exp_pos (-z)]
  have hlog_neg : Real.log (1 - Real.exp (-z)) ≤ 0 := Real.log_nonpos (le_of_lt hpos) (le_of_lt hlt1)
  rw [abs_of_nonpos hlog_neg]
  by_cases hz1 : 1 ≤ z
  · apply le_trans _ (le_max_left _ _)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_le : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he1
    have hge : Real.exp (-1) ≤ 1 - Real.exp (-z) := by linarith
    have hlog := Real.log_le_log (Real.exp_pos (-1)) hge
    rw [Real.log_exp] at hlog
    linarith
  · push Not at hz1
    apply le_trans _ (le_max_right _ _)
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hz) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hprod : 1 ≤ (1 + z + z ^ 2 / 2) * (1 - z / 2) := by
      have h1 : (1 + z + z ^ 2 / 2) * (1 - z / 2) - 1 = z / 2 * (1 - z ^ 2 / 2) := by ring
      have hz2 : z ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hmul : 1 ≤ Real.exp z * (1 - z / 2) :=
      le_trans hprod (mul_le_mul_of_nonneg_right hsum (by linarith))
    have hexp_le : Real.exp (-z) ≤ 1 - z / 2 := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp z := Real.exp_pos z
      rw [inv_le_iff_one_le_mul₀' hexp_pos]
      exact hmul
    have hge : z / 2 ≤ 1 - Real.exp (-z) := by linarith
    have hlog := Real.log_le_log (by positivity) hge
    have hlog_inv : -Real.log (z / 2) = Real.log (2 / z) := by
      rw [← Real.log_inv, inv_div]
    linarith
