import OMAStatements.S_mo_141322

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · simp [Matrix.det_fin_three, OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar_apply]
    ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar_apply, Matrix.diagonal_apply]
    ring
