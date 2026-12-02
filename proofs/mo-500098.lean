import OMAStatements.S_mo_500098

open OMA.S_mo_500098

theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![4, 15; 45, 169]
  let N : Matrix (Fin 2) (Fin 2) ℤ := !![169, -15; -45, 4]
  let A : GL (Fin 2) ℤ := ⟨M, N, by
    ext i j
    fin_cases i <;> fin_cases j <;> decide, by
    ext i j
    fin_cases i <;> fin_cases j <;> decide⟩
  let ρ := Int.castRingHom (ZMod 15)
  have hM : M.map ρ = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hN : N.map ρ = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨A, ?_, ?_⟩
  · intro X
    change (M * X * N).map ρ = X.map ρ
    rw [Matrix.map_mul, Matrix.map_mul, hM, hN]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (4 : ZMod 15) * 4 = 1 by decide]
  · intro B hB
    constructor <;> intro h
    · subst B
      change M.map ρ = 1 at hB
      exact (by decide : (M.map ρ) 0 0 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) 0 0)
        (congrFun (congrFun hB 0) 0)
    · subst B
      change (-M).map ρ = 1 at hB
      exact (by decide : ((-M).map ρ) 0 0 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) 0 0)
        (congrFun (congrFun hB 0) 0)
