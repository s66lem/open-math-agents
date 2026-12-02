import OMAStatements.S_mo_80340

theorem OMA.solution : type_of% @OMA.S_mo_80340.main := by
  intro k m A U B hA hB hS
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hSdet : IsUnit (B⁻¹ + U.transpose * A⁻¹ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hSS : (B⁻¹ + U.transpose * A⁻¹ * U) * (B⁻¹ + U.transpose * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hSdet
  let S := B⁻¹ + U.transpose * A⁻¹ * U
  let W := A⁻¹ - A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹
  apply Matrix.inv_eq_right_inv
  change (A + U * B * U.transpose) * W = 1
  have h1 : (A + U * B * U.transpose) * W =
      A * A⁻¹ + U * B * U.transpose * A⁻¹ -
      A * A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹ -
      U * B * U.transpose * A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹ := by
    dsimp [W]
    simp only [mul_sub, add_mul, Matrix.mul_assoc]
    abel
  rw [h1, hAA, Matrix.one_mul]
  have h2 : U * S⁻¹ * U.transpose * A⁻¹ + U * B * U.transpose * A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹ =
      U * B * (B⁻¹ + U.transpose * A⁻¹ * U) * S⁻¹ * U.transpose * A⁻¹ := by
    have hUB : (U * B) * B⁻¹ = U := by
      rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
    simp only [Matrix.mul_add, Matrix.add_mul, hUB] <;> simp only [Matrix.mul_assoc]
  have hS1 : S * S⁻¹ = 1 := hSS
  have h3 : U * B * (B⁻¹ + U.transpose * A⁻¹ * U) * S⁻¹ * U.transpose * A⁻¹ =
      U * B * U.transpose * A⁻¹ := by
    change U * B * S * S⁻¹ * U.transpose * A⁻¹ = _
    rw [Matrix.mul_assoc (U * B) S S⁻¹, hS1, Matrix.mul_one]
  have h4 : U * S⁻¹ * U.transpose * A⁻¹ + U * B * U.transpose * A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹ =
      U * B * U.transpose * A⁻¹ := h2.trans h3
  calc 1 + U * B * U.transpose * A⁻¹ - U * S⁻¹ * U.transpose * A⁻¹ -
        U * B * U.transpose * A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹
      = 1 + U * B * U.transpose * A⁻¹ -
        (U * S⁻¹ * U.transpose * A⁻¹ + U * B * U.transpose * A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹) := by
        abel
    _ = 1 + U * B * U.transpose * A⁻¹ - U * B * U.transpose * A⁻¹ := by rw [h4]
    _ = 1 := by abel
