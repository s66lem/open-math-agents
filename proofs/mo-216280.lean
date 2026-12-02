import OMAStatements.S_mo_216280
import Mathlib

open OMA.S_mo_216280

theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    intro s
    norm_num [normSq, Prod.smul_mk, smul_eq_mul]
    nlinarith [sq_nonneg (s - 1 / 2)]
  · refine ⟨2 / 5, by norm_num, ?_⟩
    intro s
    norm_num [normSq, Prod.smul_mk, smul_eq_mul]
    nlinarith [sq_nonneg (s - 2 / 5)]
  · refine ⟨3 / 5, by norm_num, ?_⟩
    intro s
    norm_num [normSq, Prod.smul_mk, smul_eq_mul]
    nlinarith [sq_nonneg (s - 3 / 5)]
  · rintro ⟨t, ht, h⟩
    have hu : t ≤ 1 := ht.2
    have hs := h (3 / 2)
    norm_num [normSq, Prod.smul_mk, smul_eq_mul] at hs
    nlinarith [sq_nonneg (1 - t)]
  · norm_num [Matrix.det_fin_two]
  · norm_num [Matrix.det_fin_two]
