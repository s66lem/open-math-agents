import OMAStatements.S_mo_381310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  change ((Complex.normSq (f x) + Complex.normSq (g x) : ℝ) : ℂ) = 0 ↔ f x = 0 ∧ g x = 0
  rw [Complex.ofReal_eq_zero]
  rw [add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_eq_zero]
