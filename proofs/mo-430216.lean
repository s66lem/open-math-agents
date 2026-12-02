import OMAStatements.S_mo_430216
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  intro E _ _ _ R k r hsym hk hsec U V Vpp hU hV hVpp
  refine ⟨by rw [hVpp, norm_neg], ?_⟩
  have hsymB : ∀ X Y : E, ⟪R X U U, Y⟫ = ⟪R Y U U, X⟫ := by
    intro X Y
    calc
      ⟪R X U U, Y⟫ = ⟪R U Y X, U⟫ := hsym.2.2.1 X U U Y
      _ = -⟪R U Y U, X⟫ := hsym.2.1 U Y X U
      _ = -⟪-(R Y U U), X⟫ := by rw [hsym.1 U Y U]
      _ = ⟪R Y U U, X⟫ := by simp
  have hdiag : ∀ X : E, 0 ≤ ⟪R X U U, X⟫ ∧ ⟪R X U U, X⟫ ≤ k * ‖X‖ ^ 2 * ‖U‖ ^ 2 := by
    intro X
    have h := hsec X U
    refine ⟨h.1, le_trans h.2 ?_⟩
    have hsq : 0 ≤ ⟪X, U⟫ ^ 2 := sq_nonneg _
    nlinarith
  let w : E := R V U U
  by_cases hw : w = 0
  · rw [show R V U U = 0 from hw, norm_zero]
    positivity
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let W : E := ‖w‖⁻¹ • w
    have hWnorm : ‖W‖ = 1 := by
      simp [W, norm_smul, inv_mul_cancel₀ hwnorm.ne']
    have hBW : ⟪R V U U, W⟫ = ‖w‖ := by
      change ⟪w, ‖w‖⁻¹ • w⟫ = ‖w‖
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hwnorm.ne']
    have hcs : ⟪R V U U, W⟫ ^ 2 ≤ ⟪R V U U, V⟫ * ⟪R W U U, W⟫ := by
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪R V U U, V⟫ + 2 * t * ⟪R V U U, W⟫ + ⟪R W U U, W⟫ := by
        intro t
        have hpos := (hdiag (t • V + W)).1
        have hexp : ⟪R (t • V + W) U U, t • V + W⟫ =
            t ^ 2 * ⟪R V U U, V⟫ + 2 * t * ⟪R V U U, W⟫ + ⟪R W U U, W⟫ := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial, hsymB W V]
          ring
        linarith
      by_cases hV0 : ⟪R V U U, V⟫ = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * ⟪R V U U, W⟫ + ⟪R W U U, W⟫ := fun t => by
          simpa [hV0] using hquad t
        have hzero : ⟪R V U U, W⟫ = 0 := by
          by_contra hne
          have hbad := hlin (-(⟪R W U U, W⟫ + 1) / (2 * ⟪R V U U, W⟫))
          have hmul : 2 * (-(⟪R W U U, W⟫ + 1) / (2 * ⟪R V U U, W⟫)) * ⟪R V U U, W⟫ =
              -(⟪R W U U, W⟫ + 1) := by field_simp [hne]
          linarith
        rw [hzero, hV0]
        norm_num
      · have hVpos : 0 < ⟪R V U U, V⟫ := lt_of_le_of_ne (hdiag V).1 (Ne.symm hV0)
        have hmin := hquad (-⟪R V U U, W⟫ / ⟪R V U U, V⟫)
        have hmul : (-⟪R V U U, W⟫ / ⟪R V U U, V⟫) ^ 2 * ⟪R V U U, V⟫ +
            2 * (-⟪R V U U, W⟫ / ⟪R V U U, V⟫) * ⟪R V U U, W⟫ + ⟪R W U U, W⟫ =
            (⟪R V U U, V⟫ * ⟪R W U U, W⟫ - ⟪R V U U, W⟫ ^ 2) / ⟪R V U U, V⟫ := by
          field_simp [hVpos.ne']
          ring
        rw [hmul] at hmin
        have hnum : 0 ≤ ⟪R V U U, V⟫ * ⟪R W U U, W⟫ - ⟪R V U U, W⟫ ^ 2 :=
          (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hVpos))
        linarith
    have hVbound : ⟪R V U U, V⟫ ≤ k * r ^ 2 := by
      have h1 := (hdiag V).2
      have hVsq : ‖V‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg V]
      have hUsq : ‖U‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg U]
      nlinarith [mul_nonneg hk (sq_nonneg ‖U‖)]
    have hWbound : ⟪R W U U, W⟫ ≤ k * r ^ 2 := by
      have h1 := (hdiag W).2
      rw [hWnorm, one_pow, mul_one] at h1
      have hUsq : ‖U‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg U]
      nlinarith
    have hsq_bound : ‖w‖ ^ 2 ≤ (k * r ^ 2) ^ 2 := by
      rw [← hBW]
      rw [pow_two (k * r ^ 2)]
      exact hcs.trans (mul_le_mul hVbound hWbound (hdiag W).1 (mul_nonneg hk (sq_nonneg r)))
    nlinarith [norm_nonneg w, show 0 ≤ k * r ^ 2 by positivity]
