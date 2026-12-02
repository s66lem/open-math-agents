import OMAStatements.S_mo_373923
import Mathlib

open OMA.S_mo_373923

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro h
  have htop : (1 : ℕ∞) < (⊤ : Ideal ℚ).height := by
    rw [Ideal.height_top]
    exact ENat.natCast_lt_top 1
  obtain ⟨P, hP, hp, _⟩ := h ℚ ⊤ 1 htop
  letI : P.IsPrime := hP
  rw [Ideal.eq_bot_of_prime P, Ideal.height_bot] at hp
  exact zero_ne_one hp
