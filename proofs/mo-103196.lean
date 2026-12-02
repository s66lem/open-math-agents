import OMAStatements.S_mo_103196
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨by intro h; have := congr_arg (fun p : (ZMod 2)[X] => p.coeff 0) h; simp at this, ?_⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2 : ZMod 2) = 0 by decide)
  have hf_mul : OMA.S_mo_103196.f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
    unfold OMA.S_mo_103196.f
    have h : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) -
        (X ^ (N + 1) + X ^ N + X ^ 4 + 1) = 2 * (X ^ 3 + X ^ 2 + X) := by
      rw [pow_succ]; ring
    rw [h2, zero_mul] at h
    exact sub_eq_zero.mp h
  have hg_mul : OMA.S_mo_103196.g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
    unfold OMA.S_mo_103196.g
    have h : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) -
        (X ^ (N + 1) + X ^ N + X ^ 5 + 1) = 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by
      rw [pow_succ]; ring
    rw [h2, zero_mul] at h
    exact sub_eq_zero.mp h
  have hsupp_f : (OMA.S_mo_103196.f N).support = {N, 3, 2, 1, 0} := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
      OMA.S_mo_103196.f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    by_cases hkN : k = N
    · subst k; simp [show N ≠ 3 by omega, show N ≠ 2 by omega, show N ≠ 1 by omega, show N ≠ 0 by omega, eq_comm]
    · by_cases hk3 : k = 3
      · subst hk3; simp [show (3 : ℕ) ≠ N by omega, eq_comm]
      · by_cases hk2 : k = 2
        · subst hk2; simp [show (2 : ℕ) ≠ N by omega, eq_comm]
        · by_cases hk1 : k = 1
          · subst hk1; simp [show (1 : ℕ) ≠ N by omega, eq_comm]
          · by_cases hk0 : k = 0
            · subst hk0; simp [show (0 : ℕ) ≠ N by omega, eq_comm]
            · simp [hkN, hk3, hk2, hk1, hk0, Ne.symm]
  have hsupp_g : (OMA.S_mo_103196.g N).support = {N, 4, 3, 2, 1, 0} := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
      OMA.S_mo_103196.g, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    by_cases hkN : k = N
    · subst k; simp [show N ≠ 4 by omega, show N ≠ 3 by omega, show N ≠ 2 by omega, show N ≠ 1 by omega, show N ≠ 0 by omega, eq_comm]
    · by_cases hk4 : k = 4
      · subst hk4; simp [show (4 : ℕ) ≠ N by omega, eq_comm]
      · by_cases hk3 : k = 3
        · subst hk3; simp [show (3 : ℕ) ≠ N by omega, eq_comm]
        · by_cases hk2 : k = 2
          · subst hk2; simp [show (2 : ℕ) ≠ N by omega, eq_comm]
          · by_cases hk1 : k = 1
            · subst hk1; simp [show (1 : ℕ) ≠ N by omega, eq_comm]
            · by_cases hk0 : k = 0
              · subst hk0; simp [show (0 : ℕ) ≠ N by omega, eq_comm]
              · simp [hkN, hk4, hk3, hk2, hk1, hk0, Ne.symm]
  have hsupp_fm : (OMA.S_mo_103196.f N * (X + 1)).support = {N + 1, N, 4, 0} := by
    rw [hf_mul]
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hkN1 : k = N + 1
    · subst k; simp [show N + 1 ≠ N by omega, show N + 1 ≠ 4 by omega, show N + 1 ≠ 0 by omega, eq_comm]
    · by_cases hkN : k = N
      · subst k; simp [show N ≠ N + 1 by omega, show N ≠ 4 by omega, show N ≠ 0 by omega, eq_comm]
      · by_cases hk4 : k = 4
        · subst hk4; simp [show (4 : ℕ) ≠ N + 1 by omega, show (4 : ℕ) ≠ N by omega, eq_comm]
        · by_cases hk0 : k = 0
          · subst hk0; simp [show (0 : ℕ) ≠ N + 1 by omega, show (0 : ℕ) ≠ N by omega, eq_comm]
          · simp [hkN1, hkN, hk4, hk0, Ne.symm]
  have hsupp_gm : (OMA.S_mo_103196.g N * (X + 1)).support = {N + 1, N, 5, 0} := by
    rw [hg_mul]
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hkN1 : k = N + 1
    · subst k; simp [show N + 1 ≠ N by omega, show N + 1 ≠ 5 by omega, show N + 1 ≠ 0 by omega, eq_comm]
    · by_cases hkN : k = N
      · subst k; simp [show N ≠ N + 1 by omega, show N ≠ 5 by omega, show N ≠ 0 by omega, eq_comm]
      · by_cases hk5 : k = 5
        · subst hk5; simp [show (5 : ℕ) ≠ N + 1 by omega, show (5 : ℕ) ≠ N by omega, eq_comm]
        · by_cases hk0 : k = 0
          · subst hk0; simp [show (0 : ℕ) ≠ N + 1 by omega, show (0 : ℕ) ≠ N by omega, eq_comm]
          · simp [hkN1, hkN, hk5, hk0, Ne.symm]
  unfold OMA.S_mo_103196.weight
  rw [hsupp_f, hsupp_g, hsupp_fm, hsupp_gm]
  have hwf : ({N, 3, 2, 1, 0} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    decide
  have hwg : ({N, 4, 3, 2, 1, 0} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    decide
  have hwfm : ({N + 1, N, 4, 0} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega)]
    decide
  have hwgm : ({N + 1, N, 5, 0} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega)]
    decide
  omega
