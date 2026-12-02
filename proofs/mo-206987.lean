import OMAStatements.S_mo_206987

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score hInt hIntProd hEq K hK hBound
  have h1 : (1 : ℝ) ≤ ∫ ω, |θhat ω - θ| * K ∂μ := by
    rw [← hEq]
    apply MeasureTheory.integral_mono_ae hIntProd (hInt.abs.mul_const K)
    filter_upwards [hBound] with ω hω
    calc
      (θhat ω - θ) * score ω ≤ |(θhat ω - θ) * score ω| := le_abs_self _
      _ = |θhat ω - θ| * |score ω| := abs_mul _ _
      _ ≤ |θhat ω - θ| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  rw [MeasureTheory.integral_mul_const] at h1
  rw [div_le_iff₀ hK]
  linarith
