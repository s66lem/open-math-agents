import OMAStatements.S_mo_369965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369965.main := by
  intro D _ Ω _ μ n X v t hv ht
  constructor
  · intro Y _
    refine MeasureTheory.lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    exact Finset.sum_le_sum fun i _ => dist_triangle _ _ _
  · refine ⟨fun i ω => X (Fin.castSucc i) ω, fun i ω => ?_, ?_⟩
    · rw [dist_self]
      positivity
    · simp [OMA.S_mo_369965.totalDetourDistance, OMA.S_mo_369965.totalDirectDistance]
