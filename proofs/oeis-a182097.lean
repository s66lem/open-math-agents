import OMAStatements.S_oeis_a182097

open PowerSeries OMA.S_oeis_a182097

theorem OMA.solution : type_of% @OMA.S_oeis_a182097.main := by
  ext n
  rw [mul_sub, mul_sub, mul_one, map_sub, map_sub]
  rcases n with _ | _ | _ | n
  · simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X_pow, d]
  · simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X_pow, d]
  · simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X_pow, d]
  · change coeff (n + 3) (mk d) - coeff ((n + 1) + 2) (mk d * X ^ 2) -
      coeff (n + 3) (mk d * X ^ 3) = coeff (n + 3) (1 : PowerSeries ℤ)
    rw [coeff_mul_X_pow, coeff_mul_X_pow]
    simp [d]
