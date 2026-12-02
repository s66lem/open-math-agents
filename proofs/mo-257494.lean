import OMAStatements.S_mo_257494

open MeasureTheory OMA.S_mo_257494

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hneg (x : ℝ) (hx : x < 0) : F x = 0 := by
    unfold F
    have he (v : ℝ) : v + x - v = x := by ring
    simp only [he, not_le.mpr hx, if_false, intervalIntegral.integral_zero]
  have hpos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3 / 4) :
      F x = (3 / 4 - x)^2 / 2 := by
    let t : ℝ := 1 / 4 + x
    have ht₀ : 0 ≤ t := by dsimp [t]; linarith
    have ht₁ : t ≤ 1 := by dsimp [t]; linarith
    let g (v : ℝ) := max (v - t) 0
    have hcont : Continuous g := (continuous_id.sub continuous_const).max continuous_const
    have hF : F x = ∫ v in (0:ℝ)..1, g v := by
      unfold F
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [if_pos (show 0 ≤ v + x - v by linarith)]
      change max (v - 1 / 4 - x) 0 = max (v - (1 / 4 + x)) 0
      rw [sub_sub]
    have hleft : (∫ v in (0:ℝ)..t, g v) = 0 := by
      calc
        _ = (∫ _ in (0:ℝ)..t, (0:ℝ)) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [Set.uIcc_of_le ht₀] at hv
          exact max_eq_right (sub_nonpos.mpr hv.2)
        _ = 0 := intervalIntegral.integral_zero
    have hright : (∫ v in t..(1:ℝ), g v) = ∫ v in t..(1:ℝ), v - t := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le ht₁] at hv
      exact max_eq_left (sub_nonneg.mpr hv.1)
    rw [hF, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1), hleft, zero_add, hright]
    have hid : (∫ v in t..(1:ℝ), v) = (1 ^ 2 - t ^ 2) / 2 := integral_id
    rw [intervalIntegral.integral_sub (f := fun v : ℝ => v) (g := fun _ => t)
      (continuous_id.intervalIntegrable t 1) (continuous_const.intervalIntegrable t 1),
      hid, intervalIntegral.integral_const]
    change (1 ^ 2 - t ^ 2) / 2 - (1 - t) * t = (3 / 4 - x)^2 / 2
    dsimp [t]
    ring
  refine ⟨hneg, hpos, ?_⟩
  intro hc
  have h0 : 0 < F 0 := by rw [hpos 0 (by norm_num) (by norm_num)]; norm_num
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (F 0) h0
  have hx : -(δ / 2) < 0 := by linarith
  have hd : dist (-(δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hx]
    linarith
  have hh := hclose hd
  rw [hneg _ hx, Real.dist_eq, zero_sub, abs_neg, abs_of_pos h0] at hh
  exact (lt_irrefl _ hh)
