import OMAStatements.S_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  constructor
  · intro h
    constructor
    · ext i
      have hi := congr_fun (congr_fun h (Sum.inr (Sum.inr i))) (Sum.inl ())
      simpa [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply] using hi
    · ext i j
      have hij := congr_fun (congr_fun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
      simp only [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.neg_apply, Matrix.one_apply, mul_zero, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero, neg_zero, mul_neg, neg_mul, ite_mul, one_mul, mul_ite,
        mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
      change B j i = B i j
      linarith
  · rintro ⟨rfl, hB⟩
    ext (⟨⟩ | i | i) (⟨⟩ | j | j)
    all_goals
      simp only [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
        neg_zero, mul_neg, neg_mul, ite_mul, one_mul, mul_ite, mul_one,
         Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hBij : B j i = B i j := congr_fun (congr_fun hB i) j
    linarith
