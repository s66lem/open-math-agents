import OMAStatements.S_mo_409365

private lemma two_mul_sin_mul_cos (a b : ℝ) :
    2 * Real.sin a * Real.cos b = Real.sin (b + a) - Real.sin (b - a) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_409365.main := by
  have hsin21 : Real.sin (Real.pi / 21) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hsin7 : Real.sin (Real.pi / 7) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hsum_all :
      Real.cos (Real.pi / 21) + Real.cos (3 * Real.pi / 21) + Real.cos (5 * Real.pi / 21) +
      Real.cos (7 * Real.pi / 21) + Real.cos (9 * Real.pi / 21) + Real.cos (11 * Real.pi / 21) +
      Real.cos (13 * Real.pi / 21) + Real.cos (15 * Real.pi / 21) + Real.cos (17 * Real.pi / 21) +
      Real.cos (19 * Real.pi / 21) = 1 / 2 := by
    have hmul :
        2 * Real.sin (Real.pi / 21) *
          (Real.cos (Real.pi / 21) + Real.cos (3 * Real.pi / 21) + Real.cos (5 * Real.pi / 21) +
           Real.cos (7 * Real.pi / 21) + Real.cos (9 * Real.pi / 21) + Real.cos (11 * Real.pi / 21) +
           Real.cos (13 * Real.pi / 21) + Real.cos (15 * Real.pi / 21) + Real.cos (17 * Real.pi / 21) +
           Real.cos (19 * Real.pi / 21)) = Real.sin (Real.pi / 21) := by
      have t1 := two_mul_sin_mul_cos (Real.pi / 21) (Real.pi / 21)
      have t3 := two_mul_sin_mul_cos (Real.pi / 21) (3 * Real.pi / 21)
      have t5 := two_mul_sin_mul_cos (Real.pi / 21) (5 * Real.pi / 21)
      have t7 := two_mul_sin_mul_cos (Real.pi / 21) (7 * Real.pi / 21)
      have t9 := two_mul_sin_mul_cos (Real.pi / 21) (9 * Real.pi / 21)
      have t11 := two_mul_sin_mul_cos (Real.pi / 21) (11 * Real.pi / 21)
      have t13 := two_mul_sin_mul_cos (Real.pi / 21) (13 * Real.pi / 21)
      have t15 := two_mul_sin_mul_cos (Real.pi / 21) (15 * Real.pi / 21)
      have t17 := two_mul_sin_mul_cos (Real.pi / 21) (17 * Real.pi / 21)
      have t19 := two_mul_sin_mul_cos (Real.pi / 21) (19 * Real.pi / 21)
      have h20 : Real.sin (19 * Real.pi / 21 + Real.pi / 21) = Real.sin (Real.pi / 21) := by
        have : 19 * Real.pi / 21 + Real.pi / 21 = Real.pi - Real.pi / 21 := by ring
        rw [this, Real.sin_pi_sub]
      have h0 : Real.sin (Real.pi / 21 - Real.pi / 21) = 0 := by simp
      have e2 : Real.pi / 21 + Real.pi / 21 = 3 * Real.pi / 21 - Real.pi / 21 := by ring
      have e4 : 3 * Real.pi / 21 + Real.pi / 21 = 5 * Real.pi / 21 - Real.pi / 21 := by ring
      have e6 : 5 * Real.pi / 21 + Real.pi / 21 = 7 * Real.pi / 21 - Real.pi / 21 := by ring
      have e8 : 7 * Real.pi / 21 + Real.pi / 21 = 9 * Real.pi / 21 - Real.pi / 21 := by ring
      have e10 : 9 * Real.pi / 21 + Real.pi / 21 = 11 * Real.pi / 21 - Real.pi / 21 := by ring
      have e12 : 11 * Real.pi / 21 + Real.pi / 21 = 13 * Real.pi / 21 - Real.pi / 21 := by ring
      have e14 : 13 * Real.pi / 21 + Real.pi / 21 = 15 * Real.pi / 21 - Real.pi / 21 := by ring
      have e16 : 15 * Real.pi / 21 + Real.pi / 21 = 17 * Real.pi / 21 - Real.pi / 21 := by ring
      have e18 : 17 * Real.pi / 21 + Real.pi / 21 = 19 * Real.pi / 21 - Real.pi / 21 := by ring
      rw [e2] at t1; rw [e4] at t3; rw [e6] at t5; rw [e8] at t7; rw [e10] at t9
      rw [e12] at t11; rw [e14] at t13; rw [e16] at t15; rw [e18] at t17
      rw [h0] at t1; rw [h20] at t19
      linarith
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsin21)
    linarith
  have hsum_3 :
      Real.cos (3 * Real.pi / 21) + Real.cos (9 * Real.pi / 21) + Real.cos (15 * Real.pi / 21) = 1 / 2 := by
    have hmul :
        2 * Real.sin (Real.pi / 7) *
          (Real.cos (Real.pi / 7) + Real.cos (3 * Real.pi / 7) + Real.cos (5 * Real.pi / 7)) =
        Real.sin (Real.pi / 7) := by
      have s1 := two_mul_sin_mul_cos (Real.pi / 7) (Real.pi / 7)
      have s3 := two_mul_sin_mul_cos (Real.pi / 7) (3 * Real.pi / 7)
      have s5 := two_mul_sin_mul_cos (Real.pi / 7) (5 * Real.pi / 7)
      have h6 : Real.sin (5 * Real.pi / 7 + Real.pi / 7) = Real.sin (Real.pi / 7) := by
        have : 5 * Real.pi / 7 + Real.pi / 7 = Real.pi - Real.pi / 7 := by ring
        rw [this, Real.sin_pi_sub]
      have h0 : Real.sin (Real.pi / 7 - Real.pi / 7) = 0 := by simp
      have e2 : Real.pi / 7 + Real.pi / 7 = 3 * Real.pi / 7 - Real.pi / 7 := by ring
      have e4 : 3 * Real.pi / 7 + Real.pi / 7 = 5 * Real.pi / 7 - Real.pi / 7 := by ring
      rw [e2, h0] at s1; rw [e4] at s3; rw [h6] at s5
      linarith
    have h7 : Real.cos (Real.pi / 7) + Real.cos (3 * Real.pi / 7) + Real.cos (5 * Real.pi / 7) = 1 / 2 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsin7)
      linarith
    have a1 : 3 * Real.pi / 21 = Real.pi / 7 := by ring
    have a2 : 9 * Real.pi / 21 = 3 * Real.pi / 7 := by ring
    have a3 : 15 * Real.pi / 21 = 5 * Real.pi / 7 := by ring
    rw [a1, a2, a3]
    exact h7
  have hcos_7 : Real.cos (7 * Real.pi / 21) = 1 / 2 := by
    have : 7 * Real.pi / 21 = Real.pi / 3 := by ring
    rw [this, Real.cos_pi_div_three]
  linarith
