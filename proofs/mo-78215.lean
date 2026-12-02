import OMAStatements.S_mo_78215
import Mathlib

open OMA.S_mo_78215 in
theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  have pf {p : ℕ} (h : p.Prime) : p.primeFactors = {p} := h.primeFactors
  have h34 : (34 : ℕ).primeFactors = {2,17} := by
    rw [show (34 : ℕ) = 2*17 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), pf (by norm_num), pf (by norm_num)]
    rfl
  have h1189 : (1189 : ℕ).primeFactors = {29,41} := by
    rw [show (1189 : ℕ) = 29*41 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), pf (by norm_num), pf (by norm_num)]
    rfl
  have h54 : (54 : ℕ).primeFactors = {2,3} := by
    rw [show (54 : ℕ) = 2*3^3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), pf (by norm_num), Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
    rfl
  have h329 : (329 : ℕ).primeFactors = {7,47} := by
    rw [show (329 : ℕ) = 7*47 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), pf (by norm_num), pf (by norm_num)]
    rfl
  have h108 : (108569 : ℕ).primeFactors = {151,719} := by
    rw [show (108569 : ℕ) = 151*719 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), pf (by norm_num), pf (by norm_num)]
    rfl
  have hbig : (11787336331 : ℕ).primeFactors = {67,79,1249,1783} := by
    rw [show (11787336331 : ℕ) = 67*(79*(1249*1783)) by norm_num]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [pf (by norm_num : Nat.Prime 67), pf (by norm_num : Nat.Prime 79), pf (by norm_num : Nat.Prime 1249), pf (by norm_num : Nat.Prime 1783)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [stepMinus, stepPlus, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton, not_or, Nat.reduceEqDiff, not_false_eq_true, and_self]
  all_goals norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, h34, h1189, h54, h329, h108, hbig]
  all_goals try (ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
  intro he
  have hn : (67 : ℕ) ∈ ({2,3,5,7,11,47,151,719} : Finset ℕ) ∪ (11787336329 : ℕ).primeFactors := by
    rw [he]
    simp
  have hd : ¬ (67 : ℕ) ∣ 11787336329 := by norm_num
  simpa [Nat.mem_primeFactors, hd] using hn
