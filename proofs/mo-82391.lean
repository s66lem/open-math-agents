import OMAStatements.S_mo_82391
open Filter MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82391.main) := by
  intro h
  obtain ⟨g, hg, he⟩ := h (fun _ => 1) contDiff_const.contDiffOn (by
    intro n x _
    cases n <;> simp [iteratedDeriv_const])
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have ha : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have ht : Tendsto (fun x : ℝ => ∫ t, Real.exp (-(x * t)) * g t ∂μ)
      atTop (nhds 0) := by
    have hd := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := atTop)
      (F := fun x t : ℝ => Real.exp (-(x * t)) * g t)
      (f := fun _ => (0 : ℝ)) (fun t => ‖g t‖)
      (Eventually.of_forall fun x =>
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(x * t))).aestronglyMeasurable.mul
          hg.aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        filter_upwards [ha] with t ht
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx ht.le))))
      hg.norm
      (by
        filter_upwards [ha] with t ht
        have hmul : Tendsto (fun x : ℝ => -(x * t)) atTop atBot := by
          simpa only [id_eq, neg_mul, mul_neg, mul_comm t] using
            (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 ht))
        simpa only [Function.comp_apply, zero_mul] using
          (Real.tendsto_exp_atBot.comp hmul).mul_const (g t))
    simpa using hd
  have hconst : Tendsto (fun x : ℝ => ∫ t, Real.exp (-(x * t)) * g t ∂μ)
      atTop (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact he x hx
  have hz : (0 : ℝ) = 1 := tendsto_nhds_unique ht hconst
  norm_num at hz
