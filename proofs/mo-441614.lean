import OMAStatements.S_mo_441614

open CategoryTheory CategoryTheory.Idempotents
universe u v w
open OMA.S_mo_441614

theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  refine ⟨(isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2 ?_, inferInstance⟩
  intros
  infer_instance
