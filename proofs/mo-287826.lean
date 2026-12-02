import OMAStatements.S_mo_287826

theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n a b θ C hC x
  have hmul : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have hmul' : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
  constructor
  · intro hx
    have hCx : C.mulVec x = a - Real.exp (θ ⬝ᵥ x) • b := by
      have := congrArg (· + C.mulVec x) hx
      simpa [sub_add_cancel] using this.symm
    have hx' : x = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) := by
      calc x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
        _ = (C⁻¹ * C).mulVec x := by rw [hmul']
        _ = C⁻¹.mulVec (C.mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) := by rw [hCx]
    refine ⟨θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x, ?_, ?_⟩
    · have hdot : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - Real.exp (θ ⬝ᵥ x) * (θ ⬝ᵥ C⁻¹.mulVec b) := by
        conv_lhs => rw [hx']
        simp [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hw : θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x = Real.exp (θ ⬝ᵥ x) * (θ ⬝ᵥ C⁻¹.mulVec b) := by
        linarith
      conv_lhs => arg 1; rw [hw]
      calc Real.exp (θ ⬝ᵥ x) * (θ ⬝ᵥ C⁻¹.mulVec b) *
            Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x)
          = (θ ⬝ᵥ C⁻¹.mulVec b) *
              (Real.exp (θ ⬝ᵥ x) * Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x)) := by ring
        _ = (θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp (θ ⬝ᵥ C⁻¹.mulVec a) := by
            rw [← Real.exp_add]; ring_nf
    · simpa [sub_sub_cancel] using hx'
  · rintro ⟨w, hw, rfl⟩
    have hdot : θ ⬝ᵥ C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) • b) =
        θ ⬝ᵥ C⁻¹.mulVec a - w := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hterm : Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) * (θ ⬝ᵥ C⁻¹.mulVec b) = w := by
        have hexp : Real.exp w ≠ 0 := Real.exp_ne_zero w
        apply mul_right_cancel₀ hexp
        calc Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) * (θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp w
            = (θ ⬝ᵥ C⁻¹.mulVec b) * (Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) * Real.exp w) := by ring
          _ = (θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp (θ ⬝ᵥ C⁻¹.mulVec a) := by
              rw [← Real.exp_add]; ring_nf
          _ = w * Real.exp w := hw.symm
      linarith
    rw [hdot, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, sub_self]
