import OMAStatements.S_mo_159834

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_159834.main := by
  intro h
  let f : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 (((n : ℝ) + 1) * x + 1))
  have hcont : ∀ n, Continuous (f n) := by
    intro n
    fun_prop
  have hIcc : ∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpt : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (OMA.S_mo_159834.I x)) := by
    intro x
    by_cases hx : 0 ≤ x
    · have hconst : ∀ n : ℕ, f n x = OMA.S_mo_159834.I x := by
        intro n
        simp only [f, OMA.S_mo_159834.I, if_pos hx]
        have hge : 1 ≤ ((n : ℝ) + 1) * x + 1 := by nlinarith
        rw [min_eq_left hge, max_eq_right zero_le_one]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · push Not at hx
      obtain ⟨N, hN⟩ := exists_nat_gt (-1 / x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      simp only [f, OMA.S_mo_159834.I, if_neg (not_le.mpr hx)]
      have hn' : (-1 : ℝ) / x < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have hmul : ((n : ℝ) + 1) * x + 1 ≤ 0 := by
        have h1 : (n : ℝ) * x < -1 := by
          have := (div_lt_iff_of_neg hx).mp hn'
          linarith
        nlinarith
      rw [min_eq_right (by linarith), max_eq_left hmul]
  have hbot : ∀ n, Tendsto (f n) atBot (𝓝 0) := by
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-1 / ((n : ℝ) + 1))] with x hx
    simp only [f]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ((n : ℝ) + 1) * x + 1 ≤ 0 := by
      have := (le_div_iff₀ hpos).mp hx
      linarith
    rw [min_eq_right (by linarith), max_eq_left hmul]
  have htop : ∀ n, Tendsto (f n) atTop (𝓝 1) := by
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [f]
    have hge : 1 ≤ ((n : ℝ) + 1) * x + 1 := by nlinarith
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hepi := (h f hcont hIcc hpt hbot htop 0).1 (fun n : ℕ => -1 / ((n : ℝ) + 1))
  have hu : Tendsto (fun n : ℕ => -1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hle := hepi hu
  have hzero : ∀ n : ℕ, f n (-1 / ((n : ℝ) + 1)) = 0 := by
    intro n
    simp only [f]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcalc : ((n : ℝ) + 1) * (-1 / ((n : ℝ) + 1)) + 1 = 0 := by
      field_simp [hpos]
      ring
    rw [hcalc, min_eq_right zero_le_one, max_self]
  simp_rw [hzero] at hle
  rw [Filter.liminf_const] at hle
  have hbad : ((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
    simpa only [OMA.S_mo_159834.I, le_refl, if_true] using hle
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) (EReal.coe_le_coe_iff.mp hbad)
