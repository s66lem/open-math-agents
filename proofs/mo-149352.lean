import OMAStatements.S_mo_149352

open OMA.S_mo_149352 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_149352.main := by
  intro n hn p hp
  have hpos : 0 < p := by linarith
  have hn0 : n ≠ 0 := by omega
  refine ⟨fun _ => 1, continuous_const.locallyIntegrable, ?_, ?_⟩
  · have hz (x : Fin n → ℝ) : sharpMaximal (fun _ => 1) x = 0 := by
      unfold sharpMaximal
      apply le_antisymm _ bot_le
      refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun _ => ?_
      have hpv := (Metric.measure_ball_pos (volume : Measure (Fin n → ℝ)) c hr).ne'
      have hv : volume (Metric.ball c r) ≠ ∞ := measure_ball_lt_top.ne
      rw [setAverage_const hpv hv]
      simp
    simp [hz, ENNReal.zero_rpow_of_pos hpos]
  · intro h
    have hv : (volume : Measure (Fin n → ℝ)) Set.univ = ∞ := by
      rw [volume_pi, Measure.pi_univ]
      simp [Real.volume_univ, hn0]
    have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hh := (memLp_const_iff h0 ENNReal.ofReal_ne_top).mp h
    simpa [hv] using hh
