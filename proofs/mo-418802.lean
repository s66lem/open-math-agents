import OMAStatements.S_mo_418802

open OMA.S_mo_418802

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F _
  exact ⟨Ultrafilter.of F, Ultrafilter.of_le F⟩
