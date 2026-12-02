import OMAStatements.S_arxiv_2005_03128
import Mathlib

open OMA.S_arxiv_2005_03128
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a ℓ k
  have step (c : ℤ) (j : ℕ) :
      dM a (C c * X ^ j) = C (c * ((j : ℤ) + a)) * X ^ (j + 1) := by
    cases j with
    | zero => simp [dM, d, ← C_mul, mul_assoc]
    | succ j =>
      simp only [dM, d, derivative_C_mul_X_pow, Nat.succ_sub_one, Nat.cast_succ]
      rw [show j + 1 + 1 = 2 + j by omega, pow_add (X : ℤ[X]) 2 j]
      calc
        X ^ 2 * (C (c * ((j : ℤ) + 1)) * X ^ j) +
            C c * X ^ (j + 1) * (C a * X) =
          C (c * ((j : ℤ) + 1)) * (X ^ 2 * X ^ j) +
            (C c * C a) * (X ^ 2 * X ^ j) := by
              rw [pow_succ (X : ℤ[X]) j]
              ring
        _ = C (c * ((j : ℤ) + 1 + a)) * (X ^ 2 * X ^ j) := by
          rw [← C_mul, ← add_mul, ← C_add, ← mul_add]
  have h (m : ℕ) :
      (dM a)^[m] (X ^ ℓ) =
        C ((ascPochhammer ℤ m).eval ((ℓ : ℤ) + a)) * X ^ (ℓ + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, step, ascPochhammer_succ_eval]
      simp only [Nat.cast_add, Nat.add_succ]
      congr 2
      ring
  rw [h, ← ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul,
    Ring.multichoose_eq]
  rw [show (ℓ : ℤ) + a + k - 1 = (ℓ : ℤ) + k + a - 1 by ring]
