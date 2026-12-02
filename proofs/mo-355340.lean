import OMAStatements.S_mo_355340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  have he := (LinearMap.not_hasEigenvalue_zero_tfae (Matrix.toLin' A)).out 0 3
  rw [LinearMap.det_toLin'] at he
  exact he.trans (isUnit_iff_ne_zero.symm.trans (Matrix.isUnit_iff_isUnit_det A).symm)
