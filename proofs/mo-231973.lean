import OMAStatements.S_mo_231973

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hQ hdet
  let M : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ := fromCols B (Q.submatrix id Sum.inr)
  have hprod : Q.transpose * M =
      fromBlocks ((Q.transpose.submatrix Sum.inl id) * B) 0
        ((Q.transpose.submatrix Sum.inr id) * B) 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [M, Matrix.mul_apply, Matrix.fromBlocks, Matrix.fromCols]
      | inr j =>
        have hEntry := congr_fun (congr_fun hQ (Sum.inl i)) (Sum.inr j)
        simpa [M, Matrix.mul_apply, Matrix.fromBlocks, Matrix.fromCols] using hEntry
    | inr i =>
      cases j with
      | inl j =>
        simp [M, Matrix.mul_apply, Matrix.fromBlocks, Matrix.fromCols]
      | inr j =>
        have hEntry := congr_fun (congr_fun hQ (Sum.inr i)) (Sum.inr j)
        simpa [M, Matrix.mul_apply, Matrix.fromBlocks, Matrix.fromCols, Matrix.one_apply] using hEntry
  calc
    ((Q.transpose.submatrix Sum.inl id) * B).det
      = ((Q.transpose.submatrix Sum.inl id) * B).det * (1 : Matrix (Fin l) (Fin l) ℝ).det := by
          rw [Matrix.det_one, mul_one]
    _ = (fromBlocks ((Q.transpose.submatrix Sum.inl id) * B) 0
          ((Q.transpose.submatrix Sum.inr id) * B) 1).det :=
          (Matrix.det_fromBlocks_zero₁₂ _ _ _).symm
    _ = (Q.transpose * M).det := by rw [← hprod]
    _ = Q.transpose.det * M.det := Matrix.det_mul _ _
    _ = M.det := by rw [Matrix.det_transpose, hdet, one_mul]
