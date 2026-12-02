import OMAStatements.S_mo_412115
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hbd hw hintW hintG hint1 hint2
  have h1le : R ^ 2 ≤ α := by
    have := le_trans (mul_le_mul_of_nonneg_right (le_max_left 1 (A ^ 2 + B)) (sq_nonneg R)) hα
    linarith
  have hABle : (A ^ 2 + B) * R ^ 2 ≤ α :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 (A ^ 2 + B)) (sq_nonneg R)) hα
  have hαpos : 0 < α := lt_of_lt_of_le (sq_pos_of_pos hR) h1le
  have hW_nonneg : 0 ≤ ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG_nonneg : 0 ≤ ∫ x, G x ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have hterm1 : |∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ| ≤
      (A ^ 2 + B) * ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine integral_mono hint1.norm (hintW.const_mul _) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    by_cases hf : f x = 0
    · simp [hf]
    · have hwx : 1 ≤ w x := hw x hf
      have ⟨hz, hp, hq, _⟩ := hbd x
      have hzq : |z x * q x| ≤ w x * B := by
        rw [abs_mul]
        exact mul_le_mul hz hq (abs_nonneg _) (by linarith)
      have hp2 : p x ^ 2 ≤ A ^ 2 := by nlinarith [abs_le.mp hp]
      have htri : |z x * q x + p x ^ 2| ≤ w x * B + A ^ 2 :=
        le_trans (abs_add_le _ _) (add_le_add hzq (by rw [abs_of_nonneg (sq_nonneg _)]; exact hp2))
      have hw2 : w x ≤ w x ^ 2 := by nlinarith
      have h1w2 : 1 ≤ w x ^ 2 := by nlinarith
      have hcoef : w x * B + A ^ 2 ≤ (A ^ 2 + B) * w x ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖f x‖]
  have hterm2 : ‖(8 * α / R : ℝ) • (Complex.I * ∫ x, (p x : ℂ) * star (f x) * D x ∂μ)‖ ≤
      4 * α * A ^ 2 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) +
        4 * α / R ^ 2 * (∫ x, G x ^ 2 ∂μ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, Complex.norm_I, one_mul]
    have hle1 : (8 * α / R) * ‖∫ x, (p x : ℂ) * star (f x) * D x ∂μ‖ ≤
        ∫ x, (8 * α / R) * ‖(p x : ℂ) * star (f x) * D x‖ ∂μ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    refine le_trans hle1 ?_
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hintW.const_mul _) (hintG.const_mul _)]
    refine integral_mono (hint2.norm.const_mul _) ((hintW.const_mul _).add (hintG.const_mul _)) fun x => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    by_cases hf : f x = 0
    · simp only [hf, norm_zero, mul_zero, zero_mul, zero_add]
      positivity
    · have hwx : 1 ≤ w x := hw x hf
      have ⟨_, hp, _, hD⟩ := hbd x
      have hG0 : 0 ≤ G x := le_trans (norm_nonneg _) hD
      have hmul : |p x| * ‖f x‖ * ‖D x‖ ≤ A * (w x * ‖f x‖) * G x := by
        have h0 : |p x| ≤ A * w x := by nlinarith
        have h1 : |p x| * ‖f x‖ ≤ A * (w x * ‖f x‖) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h0 (norm_nonneg (f x))
        exact mul_le_mul h1 hD (norm_nonneg _) (by positivity)
      have hyoung : (8 * α / R) * (A * (w x * ‖f x‖) * G x) ≤
          4 * α * A ^ 2 * (w x ^ 2 * ‖f x‖ ^ 2) + 4 * α / R ^ 2 * G x ^ 2 := by
        have hsq : 0 ≤ (2 * A * w x * ‖f x‖ - 2 / R * G x) ^ 2 := sq_nonneg _
        have hmulα : 0 ≤ α * (2 * A * w x * ‖f x‖ - 2 / R * G x) ^ 2 := mul_nonneg hαpos.le hsq
        have hid : 4 * α * A ^ 2 * (w x ^ 2 * ‖f x‖ ^ 2) + 4 * α / R ^ 2 * G x ^ 2 -
            (8 * α / R) * (A * (w x * ‖f x‖) * G x) =
            α * (2 * A * w x * ‖f x‖ - 2 / R * G x) ^ 2 := by
          field_simp; ring
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hmul (by positivity)) hyoung
  have hcoef1 : 2 * α * (A ^ 2 + B) + 4 * α * A ^ 2 ≤ 8 * α ^ 3 / R ^ 4 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < R ^ 4)]
    have hA2 : A ^ 2 * R ^ 2 ≤ α := by nlinarith [sq_nonneg R]
    have h1 : (A ^ 2 + B) * R ^ 4 ≤ α ^ 2 := by
      have : (A ^ 2 + B) * R ^ 4 = ((A ^ 2 + B) * R ^ 2) * R ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg R]
    have h2 : A ^ 2 * R ^ 4 ≤ α ^ 2 := by
      have : A ^ 2 * R ^ 4 = (A ^ 2 * R ^ 2) * R ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg R]
    have hexp : (2 * α * (A ^ 2 + B) + 4 * α * A ^ 2) * R ^ 4 =
        2 * α * ((A ^ 2 + B) * R ^ 4) + 4 * α * (A ^ 2 * R ^ 4) := by ring
    rw [hexp]
    nlinarith [sq_nonneg α]
  have h1abs : |2 * α * ∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ| =
      2 * α * |∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [h1abs]
  have hstep1 : 2 * α * |∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ| ≤
      2 * α * (A ^ 2 + B) * ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ := by
    have := mul_le_mul_of_nonneg_left hterm1 (show (0 : ℝ) ≤ 2 * α by positivity)
    linarith
  have hfinal : (2 * α * (A ^ 2 + B) + 4 * α * A ^ 2) * ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ ≤
      8 * α ^ 3 / R ^ 4 * ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_right hcoef1 hW_nonneg
  have hrhs : (16 * α ^ 3 / R ^ 4 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) +
      8 * α / R ^ 2 * (∫ x, G x ^ 2 ∂μ)) / 2 =
      8 * α ^ 3 / R ^ 4 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) +
      4 * α / R ^ 2 * (∫ x, G x ^ 2 ∂μ) := by ring
  rw [add_mul] at hfinal
  rw [hrhs]
  linarith
