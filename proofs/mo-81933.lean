import OMAStatements.S_mo_81933
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  intro hmain
  rcases hmain 1 zero_lt_one with ⟨U, _, _, _, hdense, hmarkov⟩
  let gFun : OMA.S_mo_81933.Interval → ℝ := fun x => if (0 : ℝ) < x.val then 1 else 0
  have hgmem : Memℓp gFun ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp [gFun]
    split_ifs <;> norm_num
  let g : OMA.S_mo_81933.BoundedFuncs := ⟨gFun, hgmem⟩
  rcases (Metric.dense_iff.mp hdense) g (1 / 4) (by norm_num) with ⟨p, hpg, hpU⟩
  rcases Set.mem_iUnion.mp hpU with ⟨n, hpn⟩
  have hcont : ContinuousOn (OMA.S_mo_81933.extension p) (Set.Ioo (-1 : ℝ) 1) :=
    (hmarkov.1 n p hpn).continuousOn
  have h0in : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hca : ContinuousAt (OMA.S_mo_81933.extension p) 0 :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds h0in)
  rcases (Metric.continuousAt_iff.mp hca) (1 / 4) (by norm_num) with ⟨δ, hδpos, hδ⟩
  let t : ℝ := min (1 / 2) (δ / 2)
  have htpos : 0 < t := by positivity
  have htle1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, htle1⟩
  have h0Icc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have htdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hp_close : |OMA.S_mo_81933.extension p t - OMA.S_mo_81933.extension p 0| < 1 / 4 := by
    simpa [Real.dist_eq] using hδ htdist
  have hnorm_lt : ‖p - g‖ < 1 / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hpg
  have h0_bound : |p ⟨0, h0Icc⟩ - g ⟨0, h0Icc⟩| < 1 / 4 := by
    have hle : ‖(p - g) ⟨0, h0Icc⟩‖ ≤ ‖p - g‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (p - g) _
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hnorm_lt
  have ht_bound : |p ⟨t, htIcc⟩ - g ⟨t, htIcc⟩| < 1 / 4 := by
    have hle : ‖(p - g) ⟨t, htIcc⟩‖ ≤ ‖p - g‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (p - g) _
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hnorm_lt
  have hg0 : g ⟨0, h0Icc⟩ = 0 := by simp [g, gFun]
  have hgt : g ⟨t, htIcc⟩ = 1 := by simp [g, gFun, htpos]
  have hext0 : OMA.S_mo_81933.extension p 0 = p ⟨0, h0Icc⟩ := by
    simp [OMA.S_mo_81933.extension, h0Icc]
  have hextt : OMA.S_mo_81933.extension p t = p ⟨t, htIcc⟩ := by
    simp [OMA.S_mo_81933.extension, htIcc]
  rw [hg0, sub_zero] at h0_bound
  rw [hgt] at ht_bound
  rw [hext0, hextt] at hp_close
  have h0 := abs_lt.mp h0_bound
  have ht := abs_lt.mp ht_bound
  have hclose := abs_lt.mp hp_close
  linarith
