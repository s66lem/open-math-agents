import OMAStatements.S_mo_428554

open OMA.S_mo_428554

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, x ^ k := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with x hx _
      apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm hx))).2
      have he := geom_sum_mul x n
      linear_combination he
    _ = ∑ k ∈ Finset.range n, ∫ x in (0 : ℝ)..1, x ^ k := by
      apply intervalIntegral.integral_finsetSum
      intro k hk
      exact (continuous_id.pow k).intervalIntegrable _ _
    _ = _ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr (by simp)
      intro k hk
      simp [integral_pow, pow_succ, add_comm]
