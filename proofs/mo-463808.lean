import OMAStatements.S_mo_463808

theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n d B C hB _ _ μ hμ
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (Matrix.diagonal d) B C (-(Matrix.diagonal d).conjTranspose)
  let M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (Matrix.diagonal d) B C.conjTranspose (-(Matrix.diagonal d).conjTranspose)
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℂ) (-1 : Matrix (Fin n) (Fin n) ℂ) 0
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 0 (-1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) 0
  have hPQ : P * Q = 1 := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hQP : Q * P = 1 := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hsim : P * (-M.conjTranspose) * Q = M' := by
    have hMconj : -M.conjTranspose =
        Matrix.fromBlocks (-(Matrix.diagonal d).conjTranspose) (-C.conjTranspose) (-B) (Matrix.diagonal d) := by
      simp [M, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, hB]
    rw [hMconj]
    simp [P, Q, M', Matrix.fromBlocks_multiply]
  have hstar : starRingEnd ℂ μ ∈ spectrum ℂ M.conjTranspose := by
    rw [spectrum.mem_iff] at hμ ⊢
    intro hunit
    apply hμ
    have hconj : star (algebraMap ℂ _ (starRingEnd ℂ μ) - M.conjTranspose) =
        algebraMap ℂ _ μ - M := by
      simp [Matrix.star_eq_conjTranspose, Matrix.algebraMap_eq_diagonal]
    rw [← hconj]
    exact hunit.star
  have hneg : -(starRingEnd ℂ μ) ∈ spectrum ℂ (-M.conjTranspose) := by
    rw [spectrum.mem_iff] at hstar ⊢
    intro hunit
    apply hstar
    have heq : algebraMap ℂ _ (starRingEnd ℂ μ) - M.conjTranspose =
        -(algebraMap ℂ _ (-(starRingEnd ℂ μ)) - (-M.conjTranspose)) := by
      rw [map_neg]
      abel
    rw [heq]
    exact hunit.neg
  change -(starRingEnd ℂ μ) ∈ spectrum ℂ M'
  rw [← hsim, spectrum.mem_iff]
  rw [spectrum.mem_iff] at hneg
  intro hunit
  apply hneg
  let u : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have heq : algebraMap ℂ _ (-(starRingEnd ℂ μ)) - (-M.conjTranspose) =
      Q * (algebraMap ℂ _ (-(starRingEnd ℂ μ)) - P * (-M.conjTranspose) * Q) * P := by
    have hcomm : Q * algebraMap ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (-(starRingEnd ℂ μ)) * P =
        algebraMap ℂ _ (-(starRingEnd ℂ μ)) := by
      rw [← Algebra.commutes, Matrix.mul_assoc, hQP, Matrix.mul_one]
    have hcancel : Q * (P * (-M.conjTranspose) * Q) * P = -M.conjTranspose := by
      calc
        Q * (P * (-M.conjTranspose) * Q) * P =
            ((Q * P) * (-M.conjTranspose)) * (Q * P) := by simp only [Matrix.mul_assoc]
        _ = -M.conjTranspose := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, hcomm, hcancel]
  rw [heq]
  exact ((u⁻¹.isUnit.mul hunit).mul u.isUnit)
