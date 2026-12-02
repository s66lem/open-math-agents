import OMAStatements.S_mo_420260

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := by
  intro h
  let f : ℝ → ℝ := fun x => if x ≤ 1 then -|x| else |x - 2| - 2
  have hf_cont : Continuous f := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_abs.neg.continuousOn)
      ((continuous_abs.comp (continuous_id.sub continuous_const)).sub continuous_const |>.continuousOn) ?_
    intro x hx
    rw [hx]
    norm_num
  have hpeak0 : OMA.S_mo_420260.StrictPeak f 0 := by
    refine ⟨1, zero_lt_one, fun x hpos hlt => ?_⟩
    simp only [sub_zero] at hpos hlt
    have hx1 : x ≤ 1 := by linarith [(abs_lt.mp hlt).2]
    simp only [f, if_pos hx1, if_pos (by norm_num : (0 : ℝ) ≤ 1), abs_zero, neg_zero]
    linarith
  have hpeak2 : OMA.S_mo_420260.StrictPeak (fun t => -f t) 2 := by
    refine ⟨1, zero_lt_one, fun x hpos hlt => ?_⟩
    have hx1 : ¬ (x ≤ 1) := by linarith [(abs_lt.mp hlt).1]
    simp only [f, if_neg hx1, if_neg (by norm_num : ¬ ((2 : ℝ) ≤ 1)), sub_self, abs_zero]
    linarith
  let z : ℝ → OMA.S_mo_420260.Plane → ℝ := fun _ _ => 0
  obtain ⟨η, hη, hres⟩ := h f 0 2 z hf_cont hpeak0 hpeak2 (fun _ => continuous_const)
    (fun d hd => ⟨1, zero_lt_one, fun _ _ _ _ => by simpa [z] using hd⟩) (1 / 2) (by norm_num)
  obtain ⟨⟨x, y⟩, hdist, hfd, _, _⟩ := hres (η / 2)
    (by rw [abs_of_pos (half_pos hη)]; linarith)
    (by rw [abs_of_pos (half_pos hη)]; linarith)
  have hdistx : |x| < 1 / 2 := by
    rw [Prod.dist_eq, max_lt_iff] at hdist
    simpa [Real.dist_eq] using hdist.1
  have hline : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hcomp := hfd.comp_hasDerivAt x hline
  simp only [Function.comp_def, OMA.S_mo_420260.Perturbed, z, add_zero,
    ContinuousLinearMap.zero_apply] at hcomp
  have hderiv_f : HasDerivAt f 0 x := by
    simpa only [add_sub_cancel_right] using hcomp.sub_const (f y)
  have hev : (fun t : ℝ => f t) =ᶠ[𝓝 x] (fun t : ℝ => -|t|) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : t ≤ 1 := by linarith [(abs_lt.mp hdistx).2, (abs_lt.mp ht).2]
    simp [f, ht1]
  have habs : HasDerivAt (fun t : ℝ => -|t|) 0 x := hderiv_f.congr_of_eventuallyEq hev.symm
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hev2 : (fun t : ℝ => -|t|) =ᶠ[𝓝 x] (fun t : ℝ => t) := by
      filter_upwards [Iio_mem_nhds hxneg] with t ht
      rw [abs_of_neg ht, neg_neg]
    have h1 := habs.congr_of_eventuallyEq hev2.symm
    have := h1.unique (hasDerivAt_id x)
    norm_num at this
  · have htend := hasDerivAt_iff_tendsto_slope_zero.mp habs
    have hmem := (Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
    obtain ⟨δ, hδ, hδ_prop⟩ := hmem
    have hpt := hδ_prop (y := δ / 2)
      (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
      (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity)
    simp only [smul_eq_mul, zero_add, abs_zero, neg_zero, sub_zero, abs_of_pos (half_pos hδ),
      dist_zero_right, Real.norm_eq_abs] at hpt
    have hcancel : (δ / 2)⁻¹ * -(δ / 2) = -1 := by field_simp [hδ.ne']
    rw [hcancel] at hpt
    norm_num at hpt
  · have hev2 : (fun t : ℝ => -|t|) =ᶠ[𝓝 x] (fun t : ℝ => -t) := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      rw [abs_of_pos ht]
    have h1 := habs.congr_of_eventuallyEq hev2.symm
    have := h1.unique (hasDerivAt_neg x)
    norm_num at this
