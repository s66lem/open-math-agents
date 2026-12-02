import OMAStatements.S_mo_162432
import Mathlib

open OMA.S_mo_162432

theorem OMA.solution : type_of% @OMA.S_mo_162432.main := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 1; 0, -1]
  let P : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![1, 1; 0, -2]
  refine ⟨A, B, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  · apply (Matrix.isUnit_iff_isUnit_det P).2
    rw [isUnit_iff_ne_zero]
    norm_num [P, Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
  · have hA : A.map PadicInt.toZMod = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
    rw [hA]
    refine ⟨!![1, 0; 0, 0], ?_, ?_, ?_, by simp⟩
    · decide
    · decide
    · decide
  · change ∀ e : Matrix (Fin 2) (Fin 2) (ZMod 2), _
    have hB : B.map PadicInt.toZMod = !![1, 1; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [B]
    rw [hB]
    intro e he hc
    let e' : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![e 0 0, e 0 1; e 1 0, e 1 1]
    have he' : e' = e := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hsmall : ∀ a b c d : ZMod 2,
        let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![a, b; c, d]
        let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
        M * M = M → M * J = J * M → M = 0 ∨ M = 1 := by decide
    have h := hsmall (e 0 0) (e 0 1) (e 1 0) (e 1 1)
    have hee : e' * e' = e' := by simpa only [he'] using he
    have hce : e' * !![1, 1; 0, 1] = !![1, 1; 0, 1] * e' := by simpa only [he'] using hc
    have hsmall' : e' = 0 ∨ e' = 1 := h hee hce
    simpa only [he'] using hsmall'
