import OMAStatements.S_mo_460068

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K hHardy ψ φ hψ_smooth hψ_supp hφ_smooth hφ_supp
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    intro y
    let ψy : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ψ (x + y)
    have hψy_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψy :=
      hψ_smooth.comp (contDiff_id.add contDiff_const)
    have hψy_supp : HasCompactSupport ψy := by
      exact hψ_supp.comp_homeomorph (Homeomorph.addRight y)
    have hh := hHardy ψy hψy_smooth hψy_supp
    have hlhs : (∫ x, ψy x ^ 2 / ‖x‖ ^ 2) = ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
      have h := integral_add_right_eq_self (μ := volume) (fun x => ψ x ^ 2 / ‖x - y‖ ^ 2) y
      simpa [ψy, add_sub_cancel_right] using h
    have hrhs : (∫ x, ‖fderiv ℝ ψy x‖ ^ 2) = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
      have hfderiv : ∀ x, fderiv ℝ ψy x = fderiv ℝ ψ (x + y) := by
        intro x
        have h1 : HasFDerivAt (fun z => z + y) (ContinuousLinearMap.id ℝ _) x :=
          (hasFDerivAt_id x).add_const y
        have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x + y)) (x + y) :=
          (hψ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact (h2.comp x h1).fderiv.trans
          (ContinuousLinearMap.comp_id _)
      simp_rw [hfderiv]
      exact integral_add_right_eq_self (μ := volume) (fun x => ‖fderiv ℝ ψ x‖ ^ 2) y
    rw [← hlhs, ← hrhs]
    exact hh
  have hφ2_int : Integrable (fun y => φ y ^ 2) volume := by
    apply (hφ_smooth.continuous.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hlhs_eq : (∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) =
      ∫ y, (∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) * φ y ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have : (fun x => ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) = fun x => (ψ x ^ 2 / ‖x - y‖ ^ 2) * φ y ^ 2 := by
      ext x; ring
    change (∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) = _
    rw [this, integral_mul_const]
  have hrhs_eq : (∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) =
      (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) * ∫ y, φ y ^ 2 := by
    simp_rw [integral_mul_const]
    exact integral_const_mul _ _
  rw [hlhs_eq, hrhs_eq]
  have hmeas_int : Integrable (fun y => (∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) * φ y ^ 2) volume := by
    refine (hφ2_int.const_mul (K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2)).mono' ?_ ?_
    · have hmeas2 : Measurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin 3) => ψ x ^ 2 / ‖x - y‖ ^ 2) :=
        ((hψ_smooth.continuous.comp continuous_snd).pow 2 |>.measurable).div
          (((continuous_snd.sub continuous_fst).norm.pow 2).measurable)
      exact (hmeas2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable).mul
        (hφ_smooth.continuous.pow 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      have hnn : 0 ≤ ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 :=
        integral_nonneg fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hpoint y) (sq_nonneg _)
  calc
    ∫ y, (∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) * φ y ^ 2
        ≤ ∫ y, (K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2) * φ y ^ 2 := by
      refine integral_mono hmeas_int (hφ2_int.const_mul _) fun y => ?_
      exact mul_le_mul_of_nonneg_right (hpoint y) (sq_nonneg _)
    _ = K * ((∫ x, ‖fderiv ℝ ψ x‖ ^ 2) * ∫ y, φ y ^ 2) := by
      rw [integral_const_mul, mul_assoc]
