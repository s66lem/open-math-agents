import OMAStatements.S_mo_422806

open OMA.S_mo_422806

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := by
  intro W A _ belief hb s _ _ p
  let f : Set W →o Set W :=
    ⟨fun q => thresholdBelief belief s (p ∩ q), by
      intro q r hqr w hw
      rcases hw with ⟨S, hS, hw⟩
      exact ⟨S, hS, fun a ha => hb a (Set.inter_subset_inter_right p hqr) (hw a ha)⟩⟩
  exact ⟨f.lfp, f.map_lfp.symm⟩
