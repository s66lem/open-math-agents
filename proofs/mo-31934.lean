import OMAStatements.S_mo_31934

open Set Metric OMA.S_mo_31934

private theorem stay {p : ℂ} {v : ℂ → ℂ} {T : ℝ} {γ : ℝ → ℂ}
    (hT : 0 < T) (hγ : γ 0 = p) (hv : v p = 0) (hd : Differentiable ℝ v)
    (hc : ContinuousOn γ (Icc 0 T))
    (hr : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ 0 (Ici t) t ∨
      HasDerivWithinAt γ (v (γ t)) (Ici t) t) :
    γ T = p := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hd p).isBigO_sub
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhds_iff.mp hC
  have hcomp : ContinuousOn (fun t => ‖v (γ t)‖) (Icc 0 T) :=
    (continuous_norm.comp hd.continuous).comp_continuousOn hc
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcomp
  let K := max 0 (max C (M / ε))
  have hK₀ : 0 ≤ K := le_max_left _ _
  have hKC : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : M / ε ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : ‖v (γ t)‖ ≤ K * ‖γ t - p‖ := by
    by_cases h : ‖γ t - p‖ < ε
    · have hmem : γ t ∈ ball p ε := by simpa only [mem_ball, dist_eq_norm] using h
      have hl : ‖v (γ t) - v p‖ ≤ C * ‖γ t - p‖ := hlocal hmem
      rw [hv, sub_zero] at hl
      exact hl.trans (mul_le_mul_of_nonneg_right hKC (norm_nonneg _))
    · have hu : ‖v (γ t)‖ ≤ M := hM ⟨t, ht, rfl⟩
      have he : M ≤ K * ε := (div_le_iff₀ hε).mp hKM
      exact hu.trans (he.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) hK₀))
  classical
  let d (t : ℝ) : ℂ := if HasDerivWithinAt γ 0 (Ici t) t then 0 else v (γ t)
  have hdr (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => γ s - p) (d t) (Ici t) t := by
    by_cases hz : HasDerivWithinAt γ 0 (Ici t) t
    · simpa only [d, if_pos hz] using hz.sub_const p
    · have ht' := (hr t ht).resolve_left hz
      simpa only [d, if_neg hz] using ht'.sub_const p
  have hdb (t : ℝ) (ht : t ∈ Ico 0 T) : ‖d t‖ ≤ K * ‖γ t - p‖ := by
    unfold d
    split
    · rw [norm_zero]
      exact mul_nonneg hK₀ (norm_nonneg _)
    · exact hb t ⟨ht.1, ht.2.le⟩
  have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hc.sub continuousOn_const) hdr (sub_eq_zero.mpr hγ) hdb T ⟨hT.le, le_rfl⟩
  exact sub_eq_zero.mp he

theorem OMA.solution : type_of% @OMA.S_mo_31934.main := by
  intro A S
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨_, _, hd, hz, hbound, hj⟩ := hv
    refine ⟨(norm_nonneg _).trans (hbound 0), ?_⟩
    intro p hp q hq
    by_contra hne
    obtain ⟨T, γ, hT, hγ, hq', hc, hr, _⟩ := hj p hp q hq hne
    exact hne ((stay hT hγ (hz p hp) hd hc hr).symm.trans hq')
  · rintro ⟨hA, hS⟩
    refine ⟨fun _ => 0, hS.countable, ?_, differentiable_const _, ?_, ?_, ?_⟩
    · intro p hp q hq hne
      exact (hne (hS hp hq)).elim
    · intro p hp
      rfl
    · intro z
      simpa using hA
    · intro p hp q hq hne
      exact (hne (hS hp hq)).elim
