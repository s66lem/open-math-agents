import OMAStatements.S_mo_166116
import Mathlib

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [u, v]
  · norm_num [Fin.sum_univ_two, u, v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have hu' : s * q 1 = 0 := by simpa [u] using (hu 1).symm
    have hq : q 1 = 0 := (mul_eq_zero.mp hu').resolve_left hs
    simpa [v, hq] using hv 1
