import OMAStatements.S_mo_23556
import Mathlib

open OMA.S_mo_23556

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23556.main) := by
  intro h
  let X : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![3 / 5, 4 / 5]]
  let y : Fin 2 → ℝ := ![4, 2]
  let a : Fin 2 → ℝ := ![2, 0]
  let b : Fin 2 → ℝ := ![0, 2]
  have hX : LinearIndependent ℝ X := by
    rw [linearIndependent_fin2]
    constructor
    · intro he
      have ht := congrFun he (1 : Fin 2)
      norm_num [X] at ht
    · intro c he
      have h0 := congrFun he (0 : Fin 2)
      have h1 := congrFun he (1 : Fin 2)
      norm_num [X, Pi.smul_apply, smul_eq_mul] at h0 h1
      linarith
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  have ha : ∀ i, coefficient X y 3 (1 / 2) a i = a i := by
    intro i
    fin_cases i <;>
      norm_num [coefficient, he0, he1, X, y, a, Fin.sum_univ_two,
        ← Real.sqrt_eq_rpow, hs]
  have hb : ∀ i, coefficient X y 3 (1 / 2) b i = b i := by
    intro i
    fin_cases i <;>
      norm_num [coefficient, he0, he1, X, y, b, Fin.sum_univ_two,
        ← Real.sqrt_eq_rpow, hs]
  have he := (h 2 1 X y 3 (1 / 2) hX (by norm_num) (by norm_num)).2 a b ha hb
  have ht := congrFun he (0 : Fin 2)
  norm_num [a, b] at ht
