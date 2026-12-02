import OMAStatements.S_mo_416719
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_416719

theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [a, T, Fin.sum_univ_succ] <;> ring
