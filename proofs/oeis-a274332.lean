import OMAStatements.S_oeis_a274332
import Mathlib

open OMA.S_oeis_a274332

private def gridRole (m p : Fin 9) : Option Bool :=
  if m = p then none
  else some (decide (m.val % 3 = p.val % 3 ∨ m.val / 3 = p.val / 3))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274332.main) := by
  intro h
  have hw : HasBalancedTournament 4 := by
    refine ⟨gridRole, ?_, ?_⟩
    · intro m
      fin_cases m <;> decide
    · intro p q hpq
      fin_cases p <;> fin_cases q <;> (first | exact (hpq rfl).elim | decide)
  have hp := (h 4 (by omega)).mp hw
  exact (by norm_num : ¬ Nat.Prime 9) hp
