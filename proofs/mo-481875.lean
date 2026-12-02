import OMAStatements.S_mo_481875

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  let a : ℝ := (5 + Real.sqrt 29) / 2
  let x : ℝ := Real.sqrt a
  have hs := Real.sqrt_nonneg (29 : ℝ)
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)
  have ha : 0 < a := by dsimp [a]; positivity
  have hx : x ^ 2 = a := Real.sq_sqrt ha.le
  have hq : a ^ 2 = 5 * a + 1 := by dsimp [a]; nlinarith
  have hmul : a * (a - 5) = 1 := by nlinarith
  have hi : a⁻¹ = a - 5 := by
    calc
      a⁻¹ = a⁻¹ * (a * (a - 5)) := by rw [hmul, mul_one]
      _ = a - 5 := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hsum : a ^ 2 + a⁻¹ ^ 2 = 27 := by rw [hi]; nlinarith
  have hprod : a ^ 2 * a⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  have h6 : a ^ 6 + a⁻¹ ^ 6 = 19602 := by
    linear_combination (a ^ 4 + 2 * a ^ 2 * a⁻¹ ^ 2 + a⁻¹ ^ 4 +
      27 * (a ^ 2 + a⁻¹ ^ 2) + 726) * hsum - 3 * (a ^ 2 + a⁻¹ ^ 2) * hprod
  change (2 : ℝ) ^ 6 * (x ^ (12 : ℤ) + x ^ (-12 : ℤ)) ^ 2 = _
  rw [zpow_neg]
  change (2 : ℝ) ^ 6 * (x ^ (12 : ℕ) + (x ^ (12 : ℕ))⁻¹) ^ 2 = _
  rw [show x ^ (12 : ℕ) = a ^ 6 by rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, hx],
    ← inv_pow, h6]
  norm_num
