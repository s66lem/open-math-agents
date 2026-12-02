import OMAStatements.S_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  apply Finset.sum_le_sum
  intro i _
  have hai : 0 ≤ a i := ha i
  have hbi : 0 ≤ b i := hb i
  have hci : 0 ≤ c i := hc i
  have habi : a i + b i = 1 := hab i
  have hai1 : a i ≤ 1 := by linarith
  have hbi1 : b i ≤ 1 := by linarith
  by_cases hca : c i * a i * c i = 0
  · rw [hca, Real.zero_rpow (by linarith), zero_mul, mul_zero]
  · have hca_pos : 0 < c i * a i * c i := lt_of_le_of_ne (by positivity) (Ne.symm hca)
    have hstep1 : (c i * a i * c i) ^ (1 + s) = (c i * a i * c i) * (c i * a i * c i) ^ s := by
      rw [Real.rpow_add hca_pos, Real.rpow_one]
    rw [hstep1]
    have hfac1 : c i * a i * c i = c i ^ 2 * a i := by ring
    have hfac2 : c i * b i * c i = c i ^ 2 * b i := by ring
    have hpow_a : (c i * a i * c i) ^ s = (c i ^ 2) ^ s * a i ^ s := by
      rw [hfac1, Real.mul_rpow (by positivity) hai]
    have hpow_b : (c i * b i * c i) ^ s = (c i ^ 2) ^ s * b i ^ s := by
      rw [hfac2, Real.mul_rpow (by positivity) hbi]
    rw [hpow_a, hpow_b]
    have has_le : a i ^ s ≤ 1 := Real.rpow_le_one hai hai1 (le_of_lt hs0)
    have hb_le : b i ≤ b i ^ s := by
      by_cases hb0 : b i = 0
      · rw [hb0, Real.zero_rpow (ne_of_gt hs0)]
      · have hb_pos : 0 < b i := lt_of_le_of_ne hbi (Ne.symm hb0)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hb_pos hbi1 (le_of_lt hs1)
    have hprod : a i ^ s * b i ≤ b i ^ s := by nlinarith [Real.rpow_nonneg hai s]
    have hc2s : 0 ≤ (c i ^ 2) ^ s := Real.rpow_nonneg (by positivity) s
    calc (c i * a i * c i) * ((c i ^ 2) ^ s * a i ^ s) * b i
        = (c i * a i * c i) * (c i ^ 2) ^ s * (a i ^ s * b i) := by ring
      _ ≤ (c i * a i * c i) * (c i ^ 2) ^ s * b i ^ s :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg hca_pos.le hc2s)
      _ = (c i ^ 2) ^ s * b i ^ s * (c i * a i * c i) := by ring
