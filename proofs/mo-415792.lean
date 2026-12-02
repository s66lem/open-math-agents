import OMAStatements.S_mo_415792

open OMA.S_mo_415792

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (n - 2)
  have hf : Asymptotics.IsEquivalent Filter.atTop f f := Asymptotics.IsEquivalent.refl
  apply (hf.div Stirling.factorial_isEquivalent_stirling).congr_right
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : Real.sqrt (2 * n * Real.pi) = Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (2 : ℝ) * n * Real.pi = (2 * Real.pi) * n by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (n : ℝ)]
  change (n : ℝ) ^ (n - 2) / (Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n) = _
  rw [hs, div_pow, ← Real.exp_nat_mul, mul_one,
    show (-(5 / 2 : ℝ)) = -((2 : ℝ) + 1 / 2) by norm_num,
    Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_ofNat]
  have hp : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hp]
  field_simp <;> ring
