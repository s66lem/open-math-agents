import OMAStatements.S_mo_44926

open OMA.S_mo_44926

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  rcases hA with ⟨_, horth⟩
  have hd := congrArg Matrix.det horth
  simpa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul] using hd
