import OMAStatements.S_mo_191601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k hn
  have hpos : 0 < k * n + 1 := Nat.succ_pos _
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (∑ i ∈ Finset.range (k * n + 1), (Polynomial.X : Polynomial ℤ) ^ i) *
        (Polynomial.X - 1) =
        (∏ d ∈ (k * n + 1).divisors.erase 1, Polynomial.cyclotomic d ℤ) *
        (Polynomial.X - 1) := by
      rw [geom_sum_mul]
      have h1mem : 1 ∈ (k * n + 1).divisors := Nat.one_mem_divisors.mpr hpos.ne'
      have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hpos ℤ
      rw [← Finset.mul_prod_erase _ _ h1mem, Polynomial.cyclotomic_one] at hprod
      rw [← hprod]
      exact mul_comm _ _
    have hne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    exact mul_right_cancel₀ hne hmul
  · intro m
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  · intro z hz
    simp only [map_sum, map_pow, Polynomial.aeval_X]
    split_ifs with hz1
    · subst hz1
      simp
    · have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      apply mul_right_cancel₀ hne
      rw [geom_sum_mul, pow_succ, mul_comm k n, pow_mul, hz, one_pow, one_mul, one_mul]
