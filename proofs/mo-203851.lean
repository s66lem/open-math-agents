import OMAStatements.S_mo_203851
import Mathlib

open OMA.S_mo_203851 Complex

theorem OMA.solution : type_of% @OMA.S_mo_203851.main := by
  intro s hneg hpos hzs hz1s hcos
  have hs0 : s ≠ 0 := by simpa using hneg 0
  have hs1 : s ≠ 1 := by simpa using hpos 0
  have h1s_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n h
    apply hpos n
    linear_combination -h
  have h1s_ne1 : 1 - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hfe1 : riemannZeta (1 - s) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) *
        riemannZeta s :=
    riemannZeta_one_sub hneg hs1
  have h2pi_pow : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    simpa using Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (2 : ℝ) by norm_num)
      Real.pi_pos.le (-s)
  have h2_mul : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have hpart2 : riemannZeta (1 - s) / riemannZeta s =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) * Complex.cos ((Real.pi : ℂ) * s / 2) * Gamma s := by
    rw [div_eq_iff hzs, hfe1, h2pi_pow]
    calc 2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Gamma s *
            Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s
        = ((2 : ℂ) * (2 : ℂ) ^ (-s)) * (Real.pi : ℂ) ^ (-s) *
            Complex.cos ((Real.pi : ℂ) * s / 2) * Gamma s * riemannZeta s := by ring
      _ = (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
            Complex.cos ((Real.pi : ℂ) * s / 2) * Gamma s * riemannZeta s := by rw [h2_mul]
  have hfe2 : riemannZeta s =
      2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) * riemannZeta (1 - s) := by
    have h := riemannZeta_one_sub h1s_neg h1s_ne1
    rwa [sub_sub_cancel] at h
  have hcos_sin : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring]
    exact Complex.cos_pi_div_two_sub _
  have h2pi_pow' : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) =
      (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    rw [show -(1 - s) = s - 1 by ring]
    simpa using Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (2 : ℝ) by norm_num)
      Real.pi_pos.le (s - 1)
  have h2_mul' : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
    conv_rhs => rw [show s = 1 + (s - 1) by ring]
    rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have hpart1 : riemannZeta s / riemannZeta (1 - s) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) * Gamma (1 - s) := by
    rw [div_eq_iff hz1s, hfe2, hcos_sin, h2pi_pow']
    calc 2 * ((2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1)) * Gamma (1 - s) *
            Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta (1 - s)
        = ((2 : ℂ) * (2 : ℂ) ^ (s - 1)) * (Real.pi : ℂ) ^ (s - 1) *
            Complex.sin ((Real.pi : ℂ) * s / 2) * Gamma (1 - s) * riemannZeta (1 - s) := by ring
      _ = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) *
            Complex.sin ((Real.pi : ℂ) * s / 2) * Gamma (1 - s) * riemannZeta (1 - s) := by rw [h2_mul']
  refine ⟨hpart1, hpart2, ?_⟩
  have hG1 : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s_neg
  have hG0 : Gamma s ≠ 0 := Complex.Gamma_ne_zero hneg
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact absurd (mul_eq_zero.mp h |>.resolve_left (by norm_num)) this
  have hPsi_ne : Psi (1 - s) ≠ 0 := by
    unfold Psi
    exact mul_ne_zero (mul_ne_zero h2pi_ne hG1) (pow_ne_zero 2 hz1s)
  rw [Complex.tan_eq_sin_div_cos, div_eq_div_iff hPsi_ne hcos]
  have h1 := hfe1
  have h2 := hfe2
  rw [hcos_sin] at h2
  unfold Psi
  have hprod1 : (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * riemannZeta s ^ 2 *
      Complex.cos ((Real.pi : ℂ) * s / 2) =
      (1 / 2 : ℂ) * riemannZeta (1 - s) * riemannZeta s := by
    linear_combination (1 / 2 : ℂ) * riemannZeta s * h1.symm
  have hprod2 : Complex.sin ((Real.pi : ℂ) * s / 2) *
      ((2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) * riemannZeta (1 - s) ^ 2) =
      (1 / 2 : ℂ) * riemannZeta s * riemannZeta (1 - s) := by
    linear_combination (1 / 2 : ℂ) * riemannZeta (1 - s) * h2.symm
  rw [hprod1, hprod2]
  ring
