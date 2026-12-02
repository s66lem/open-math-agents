import OMAStatements.S_mo_390251
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hred : OMA.S_mo_390251.ReduciblePoly (0 : Polynomial ℚ) :=
    ⟨0, 0, not_isUnit_zero, not_isUnit_zero, by simp⟩
  have hirr : Irreducible ((0 : Polynomial ℚ) + 1) := h 0 hred
  rw [zero_add] at hirr
  exact not_irreducible_one hirr
