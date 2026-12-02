import OMAStatements.S_mo_417498

open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_417498.main := by
  intro 𝕂 _ n A U V s _ hU hVV1 _ D hA B R Q G
  have hfirst : ∀ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂,
      OMA.S_mo_417498.firstRow (X * Y) = OMA.S_mo_417498.firstRow X * Y := by
    intro X Y
    ext _ j
    simp [OMA.S_mo_417498.firstRow, Matrix.mul_apply]
  have hB : B = Q * Vᴴ := by
    change Matrix.fromRows A (OMA.S_mo_417498.firstRow A) =
      Matrix.fromRows (U * D) (OMA.S_mo_417498.firstRow U * D) * Vᴴ
    rw [Matrix.fromRows_mul, hA, hfirst, hfirst]
  have hQH : Qᴴ * Q = G := by
    have h1 : Qᴴ * Q = (U * D)ᴴ * (U * D) + Rᴴ * R := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Fintype.sum_sum_type, Q, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    rw [h1]
    have hUD : (U * D)ᴴ * (U * D) = Dᴴ * D := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U D, hU,
        Matrix.one_mul]
    rw [hUD]
  have hBV : ∀ x : Fin (n + 1) → 𝕂, B *ᵥ (V *ᵥ x) = Q *ᵥ x := by
    intro x
    rw [hB, Matrix.mulVec_mulVec, Matrix.mul_assoc, hVV1, Matrix.mul_one]
  have hBH : ∀ y : Fin (n + 1) ⊕ Unit → 𝕂, Bᴴ *ᵥ y = V *ᵥ (Qᴴ *ᵥ y) := by
    intro y
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
  have hVinj : ∀ u w : Fin (n + 1) → 𝕂, V *ᵥ u = V *ᵥ w ↔ u = w := by
    intro u w
    constructor
    · intro h
      have h1 := congrArg (Vᴴ *ᵥ ·) h
      simpa only [Matrix.mulVec_mulVec, hVV1, Matrix.one_mulVec] using h1
    · rintro rfl; rfl
  have hBHB : ∀ x : Fin (n + 1) → 𝕂, (Bᴴ * B) *ᵥ (V *ᵥ x) = V *ᵥ (G *ᵥ x) := by
    intro x
    rw [← Matrix.mulVec_mulVec, hBV, hBH, Matrix.mulVec_mulVec x Qᴴ Q, hQH]
  constructor
  · intro σ x
    rw [hBHB, ← Matrix.mulVec_smul, hVinj]
  · intro σ x y
    rw [hBV, hBH, ← Matrix.mulVec_smul, hVinj]
