import OMAStatements.S_mo_471673

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f _ hf hr
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x, f x]
  have hg : ContinuousOn g (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_subtype_val
    · exact continuousOn_iff_continuous_restrict.mp hf
  have hcomp : IsCompact (g '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨s, hs⟩ := hcomp.elim_nhds_subcover (fun c => Metric.ball c r)
    (fun c _ => Metric.ball_mem_nhds c hr)
  refine ⟨s, fun x hx => ?_⟩
  have hmem : g x ∈ ⋃ c ∈ s, Metric.ball c r := hs.2 (Set.mem_image_of_mem g hx)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨c, hc, hdist⟩ := hmem
  exact ⟨c, hc, hdist.le⟩
