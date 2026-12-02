import OMAStatements.S_mo_469808
import Mathlib.Tactic

open Real

theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  have h23 : arctan (1 / 2) + arctan (1 / 3) = π / 4 := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h2_2 : 2 * arctan (1 / 2) = arctan (4 / 3) := by
    rw [two_mul, arctan_add (by norm_num)]
    norm_num
  have h1_7 : arctan 1 + arctan (1 / 7) = arctan (4 / 3) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h3_2 : 2 * arctan (1 / 3) = arctan (3 / 4) := by
    rw [two_mul, arctan_add (by norm_num)]
    norm_num
  have h3_7 : 2 * arctan (1 / 3) + arctan (1 / 7) = π / 4 := by
    rw [h3_2, arctan_add (by norm_num)]
    norm_num
  have h258 : arctan (1 / 2) + arctan (1 / 5) + arctan (1 / 8) = π / 4 := by
    rw [arctan_add (by norm_num)]
    have : ((1 / 2 : ℝ) + 1 / 5) / (1 - 1 / 2 * (1 / 5)) = 7 / 9 := by norm_num
    rw [this, arctan_add (by norm_num)]
    norm_num
  have h5_2 : 2 * arctan (1 / 5) = arctan (5 / 12) := by
    rw [two_mul, arctan_add (by norm_num)]
    norm_num
  have h5_4 : 4 * arctan (1 / 5) = arctan (120 / 119) := by
    have : (4 : ℝ) * arctan (1 / 5) = 2 * (2 * arctan (1 / 5)) := by ring
    rw [this, h5_2, two_mul, arctan_add (by norm_num)]
    norm_num
  have h1_239 : arctan 1 + arctan (1 / 239) = arctan (120 / 119) := by
    rw [arctan_add (by norm_num)]
    norm_num
  refine ⟨?_, h23, ?_, h3_7, h258⟩
  · linarith [h5_4, h1_239, arctan_one]
  · linarith [h2_2, h1_7, arctan_one]
