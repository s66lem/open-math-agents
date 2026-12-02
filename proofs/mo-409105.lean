import OMAStatements.S_mo_409105

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  constructor
  · intro hy
    apply hy 0 1
    intro a ha
    simp only [Set.mem_setOf_eq] at ha
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    fin_cases i
    · change ‖a 0‖ ≤ 1; rw [Real.norm_eq_abs]; linarith [abs_nonneg (a 1)]
    · change ‖a 1‖ ≤ 1; rw [Real.norm_eq_abs]; linarith [abs_nonneg (a 0)]
  · intro hy x r hsub
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hy0 : |y 0| ≤ 1 := by simpa [Real.norm_eq_abs] using hy 0
    have hy1 : |y 1| ≤ 1 := by simpa [Real.norm_eq_abs] using hy 1
    have h0_mem : (0 : Fin 2 → ℝ) ∈ Metric.closedBall x r :=
      hsub (by simp : |(0 : Fin 2 → ℝ) 0| + |(0 : Fin 2 → ℝ) 1| ≤ 1)
    have hr0 : 0 ≤ r := le_trans dist_nonneg (Metric.mem_closedBall.mp h0_mem)
    have hball : ∀ a : Fin 2 → ℝ, |a 0| + |a 1| ≤ 1 → ∀ i : Fin 2, |a i - x i| ≤ r := by
      intro a ha i
      have hm := Metric.mem_closedBall.mp (hsub ha)
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr0] at hm
      simpa [Real.norm_eq_abs] using hm i
    have hp0 : |1 - x 0| ≤ r := hball ![1, 0] (by norm_num) 0
    have hm0 : |-1 - x 0| ≤ r := hball ![-1, 0] (by norm_num) 0
    have hp1 : |1 - x 1| ≤ r := hball ![0, 1] (by norm_num) 1
    have hm1 : |-1 - x 1| ≤ r := hball ![0, -1] (by norm_num) 1
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr0]
    intro i
    fin_cases i
    · change ‖y 0 - x 0‖ ≤ r
      rw [Real.norm_eq_abs, abs_le]
      rcases abs_le.mp hy0 with ⟨hl, hu⟩
      exact ⟨by linarith only [hl, (abs_le.mp hm0).1], by linarith only [hu, (abs_le.mp hp0).2]⟩
    · change ‖y 1 - x 1‖ ≤ r
      rw [Real.norm_eq_abs, abs_le]
      rcases abs_le.mp hy1 with ⟨hl, hu⟩
      exact ⟨by linarith only [hl, (abs_le.mp hm1).1], by linarith only [hu, (abs_le.mp hp1).2]⟩
