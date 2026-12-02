import OMAStatements.S_mo_243099
import Mathlib

open OMA.S_mo_243099

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  let J : Mat := !![0, -1; 1, 0]
  have hmul : J * -J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hd : J.det = 1 := by norm_num [J, Matrix.det_fin_two]
  refine ⟨1, -1, J, ?_, ?_, by simp [hd], ?_, ?_⟩
  · intro i j hij
    simp [Matrix.one_apply, hij]
  · change (-1 : Mat).transpose = -1
    simp
  · rw [Matrix.inv_eq_right_inv hmul]
    simp
  · rintro ⟨H, hH⟩
    have hz : (0 : Mat) = (-1 : Mat) - 1 := by
      simpa [mul_neg] using hH
    have hh := congrArg (fun M : Mat => M 0 0) hz
    norm_num [Matrix.sub_apply, Matrix.neg_apply] at hh
