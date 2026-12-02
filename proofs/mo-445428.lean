import OMAStatements.S_mo_445428
import Mathlib

open OMA.S_mo_445428

private lemma main_eq (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    V s * Bplus s =
      -2 * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * completedRiemannZeta (1 - s) /
        (Complex.Gamma (s / 2) * Complex.Gamma ((1 - s) / 2)) := by
  have hs2 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold V Bplus
  rw [Complex.Gamma_add_one _ hs2, riemannZeta_def_of_ne_zero h1s, Complex.Gammaℝ_def]
  have hpow : (Real.pi : ℂ) ^ (s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) =
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [← Complex.cpow_sub _ _ hpi]; congr 1; ring
  calc (Real.pi : ℂ) ^ (s / 2) / (s / 2 * Complex.Gamma (s / 2)) *
        (-s * (completedRiemannZeta (1 - s) /
          ((Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2))))
      = (-s / (s / 2)) * ((Real.pi : ℂ) ^ (s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2)) *
        completedRiemannZeta (1 - s) / (Complex.Gamma (s / 2) * Complex.Gamma ((1 - s) / 2)) := by
        ring
    _ = -2 * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * completedRiemannZeta (1 - s) /
        (Complex.Gamma (s / 2) * Complex.Gamma ((1 - s) / 2)) := by
        rw [hpow, show -s / (s / 2) = -2 by field_simp]

theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  intro s hs0 hs1
  rw [main_eq s hs0 hs1, main_eq (1 - s) (sub_ne_zero.mpr hs1.symm) (by intro h; exact hs0 (by linear_combination -h)),
    sub_sub_cancel, completedRiemannZeta_one_sub, mul_comm (Complex.Gamma (s / 2))]
