import OMAStatements.S_mo_496974

open OMA.S_mo_496974

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hs
  have hd : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  have hc := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two] at hc
  have hh : (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.trace • A + 1 = 0 := by
    simpa only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      map_mul, ← Algebra.smul_def, hd, map_one, pow_two, hs] using hc
  have he : A.trace • A = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [two_smul]
    calc
      _ = (1 + 1) - (1 - A.trace • A + 1) := by abel
      _ = _ := by rw [hh, sub_zero]
  have ht : A.trace ≠ 0 := by
    intro ht
    have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
    norm_num [ht, Matrix.one_apply] at hz
  have hx : A = (2 / A.trace : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      A = A.trace⁻¹ • (A.trace • A) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = _ := by rw [he, smul_smul, div_eq_mul_inv, mul_comm]
  have hd' := congrArg Matrix.det hx
  rw [hd, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd'
  rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (hd'.symm.trans (one_pow 2).symm) with h | h
  · left; simpa [h] using hx
  · right; simpa [h] using hx
