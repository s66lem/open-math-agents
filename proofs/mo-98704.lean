import OMAStatements.S_mo_98704
import Mathlib

open OMA.S_mo_98704 in
theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]
  refine ⟨U, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.I_mul_I]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.I_mul_I]
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (0,1) (0,1)) h
    norm_num [averaged, U, Matrix.kronecker_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.star_def,
      Complex.I_mul_I] at hh
