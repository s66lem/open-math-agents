import OMAStatements.S_mo_492416

theorem OMA.solution : type_of% @OMA.S_mo_492416.main := by
  intro a b
  let r : ℝ := 1 / 3
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hne : 1 - r ≠ 0 := by norm_num [r]
  have hscale : 2 * r = 1 - r := by norm_num [r]
  have hsum (k : ℕ) : HasSum (fun n : ℕ => (2 : ℝ) ^ k * (n.choose k : ℝ) * r ^ n)
      (3 / 2) := by
    have hs := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left
      ((2 : ℝ) ^ k * r ^ k)
    have hv : (2 ^ k * r ^ k) * (1 / (1 - r) ^ (k + 1)) = (3 / 2 : ℝ) := by
      rw [← mul_pow, hscale, pow_succ]
      calc
        _ = 1 / (1 - r) := by
          field_simp [hne, pow_ne_zero k hne] <;> ring
        _ = _ := by norm_num [r]
    rw [hv] at hs
    have hshift : HasSum (fun n : ℕ => (2 : ℝ) ^ k * ((n + k).choose k : ℝ) * r ^ (n + k))
        (3 / 2) := hs.congr_fun (fun n => by rw [pow_add]; ring)
    have hzero : (∑ n ∈ Finset.range k, (2 : ℝ) ^ k * (n.choose k : ℝ) * r ^ n) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    rw [← sub_zero (3 / 2 : ℝ), ← hzero] at hshift
    exact (hasSum_nat_add_iff' k).mp hshift
  simpa only [sub_mul, sub_self] using (hsum a).sub (hsum b)
