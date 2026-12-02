import OMAStatements.S_mo_360029

open OMA.S_mo_360029

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  classical
  intro p F _ _ _ hcard χ hχ
  dsimp
  change jacobiSum χ χ = _
  split_ifs with h
  · have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right h
    calc
      jacobiSum χ χ = jacobiSum χ χ⁻¹ := congrArg (jacobiSum χ) hinv.symm
      _ = -χ (-1) := jacobiSum_nontrivial_inv hχ
      _ = -1 := ?_
    obtain ⟨a, ha⟩ : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      have hp : p % 4 < 4 := Nat.mod_lt _ (by decide)
      rw [pow_two, Nat.mul_mod]
      interval_cases (p % 4) <;> decide
    rw [ha, map_mul]
    have hm := congrArg (fun c : MulChar F ℂ => c a) h
    have han : a ≠ 0 := by
      intro hzero
      simp [hzero] at ha
    simpa [MulChar.mul_apply, MulChar.one_apply (isUnit_iff_ne_zero.mpr han)] using congrArg Neg.neg hm
  · rw [sq]
    exact jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card F : ℂ) ≠ 0)
      h (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
