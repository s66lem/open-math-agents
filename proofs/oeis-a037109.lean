import OMAStatements.S_oeis_a037109

open OMA.S_oeis_a037109 in
theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨fun n => a037109Step^[n] 3, ⟨rfl, fun n => Function.iterate_succ_apply' _ _ _⟩, ?_⟩
  intro b ⟨hb0, hbst⟩
  funext n
  induction n with
  | zero => exact hb0
  | succ k ih => rw [hbst k, ih, Function.iterate_succ_apply']
