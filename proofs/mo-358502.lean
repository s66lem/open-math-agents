import OMAStatements.S_mo_358502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358502.main := by
  intro k _ _ a b c ha hb hc hab hs
  exact Polynomial.abc ha hb hc hab hs
