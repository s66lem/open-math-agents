import OMAStatements.S_mo_431308

open MeasureTheory Set Filter OMA.S_mo_431308
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  let k : ℕ → ℝ → ℂ := fun _ => Set.indicator (Set.Ico (1 / 2 : ℝ) 1) (fun _ => (2 : ℂ))
  have hsub : Set.Ico (0 : ℝ) 1 ∩ Set.Ico (1 / 2 : ℝ) 1 = Set.Ico (1 / 2 : ℝ) 1 :=
    Set.inter_eq_right.mpr (Set.Ico_subset_Ico_left (by norm_num))
  have htail : ∀ (n : ℕ) (δ : ℝ), tail k n δ = 0 := by
    intro n δ
    unfold tail
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht1 : t < 1 / 2 := (abs_lt.mp ht.2.2).2
    have hnot : t ∉ Set.Ico (1 / 2 : ℝ) 1 := fun h => by linarith [h.1]
    simp only [k, Set.indicator_of_notMem hnot, norm_zero]
  refine ⟨k, 1 / 2, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico
    · intro _
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, hsub,
        MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (by norm_num), Complex.real_smul]
      norm_num
    · refine ⟨1, fun _ => ?_⟩
      have hnorm : (fun t : ℝ => ‖k 0 t‖) = Set.indicator (Set.Ico (1 / 2 : ℝ) 1) (fun _ => (2 : ℝ)) := by
        ext t
        change ‖(Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ => (2 : ℂ)) t‖ = _
        by_cases ht : t ∈ Set.Ico (1 / 2 : ℝ) 1
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
          exact Complex.norm_natCast 2
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
      change (∫ t in Ico (0 : ℝ) 1, ‖k 0 t‖) ≤ 1
      rw [hnorm, MeasureTheory.setIntegral_indicator measurableSet_Ico, hsub,
        MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    · intro δ _
      simp only [htail]
      exact tendsto_const_nhds
  · intro δ _
    simp only [htail]
    exact tendsto_const_nhds
