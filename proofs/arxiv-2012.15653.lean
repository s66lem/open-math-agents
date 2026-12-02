import OMAStatements.S_arxiv_2012_15653

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  have h1 : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ range n, (n.choose k : ℚ) * bernoulli k = 0 := by
    intro n hn
    have h := sum_bernoulli n
    rw [if_neg (by omega : n ≠ 1)] at h
    exact h
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hsum := h1 (n + 1) (by omega)
    rw [← mul_eq_zero_iff_left hne]
    rw [Finset.mul_sum]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) = ((n : ℚ) + 1) * (n.choose k : ℚ) := by
      have hnat : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
        have hfac : (n + 1).choose k * k.factorial * (n + 1 - k).factorial = (n + 1).factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        have hfac2 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial hkn
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, Nat.factorial_succ] at hfac
        rw [Nat.factorial_succ] at hfac
        have hpos : 0 < k.factorial * (n - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
        have hleft : ((n + 1).choose k * (n - k + 1)) * (k.factorial * (n - k).factorial) =
            ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by
          calc ((n + 1).choose k * (n - k + 1)) * (k.factorial * (n - k).factorial)
              = (n + 1).choose k * k.factorial * ((n - k + 1) * (n - k).factorial) := by ring
            _ = (n + 1) * n.factorial := hfac
            _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [← hfac2]
            _ = ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by ring
        rw [hsub]
        exact Nat.eq_of_mul_eq_mul_right hpos hleft
      have hcast : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub (by omega : k ≤ n + 1)]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hnat
    have hsub_ne : (n : ℚ) + 1 - k ≠ 0 := by
      have : (k : ℚ) ≤ n := Nat.cast_le.mpr hkn
      linarith
    field_simp [hsub_ne]
    linear_combination -bernoulli k * hchoose
  · intro n hn
    have hsum := h1 (n + 2) (by omega)
    rw [Finset.sum_range_succ] at hsum
    have hcho : ((n + 2).choose (n + 1) : ℚ) = (n : ℚ) + 2 := by
      rw [Nat.choose_succ_self_right]; push_cast; ring
    rw [hcho] at hsum
    have hfac_pos : ((n + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_right_inj' hfac_pos]
    rw [Finset.mul_sum]
    have hlhs : ∑ k ∈ range (n + 1), ((n + 2).factorial : ℚ) *
        (bernoulli (n - k) / (((n - k).factorial : ℚ) * ((k + 2).factorial : ℚ))) =
        ∑ j ∈ range (n + 1), ((n + 2).choose j : ℚ) * bernoulli j := by
      rw [← Finset.sum_range_reflect (fun j => ((n + 2).choose j : ℚ) * bernoulli j) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : n + 1 - 1 - k = n - k := by omega
      rw [hsub1]
      have hsub2 : n + 2 - (n - k) = k + 2 := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + 2 by omega)
      rw [hsub2] at hfac
      have hcast : ((n + 2).choose (n - k) : ℚ) * ((n - k).factorial : ℚ) * ((k + 2).factorial : ℚ) =
          ((n + 2).factorial : ℚ) := by exact_mod_cast hfac
      have hf1 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((k + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2]
      linear_combination -bernoulli (n - k) * hcast
    rw [hlhs]
    have hrhs : ((n + 2).factorial : ℚ) * (-bernoulli (n + 1) / ((n + 1).factorial : ℚ)) =
        -((n : ℚ) + 2) * bernoulli (n + 1) := by
      have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hf2]
      field_simp [hf1]
    rw [hrhs]
    linarith
  · intro n hodd hne1
    have hn0 : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hodd
    exact bernoulli_eq_zero_of_odd hodd (by omega)
  · intro n hn
    have hz := riemannZeta_two_mul_nat (by omega : n ≠ 0)
    rw [hz]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hpow : (2 : ℂ) * (2 : ℂ) ^ (2 * n - 1) = (2 : ℂ) ^ (2 * n) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)]
    have hsign : ((-1 : ℂ) ^ (n + 1)) * ((-1 : ℂ) ^ (n + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_pow]
    field_simp [hpi, hfac, h2]
    rw [pow_two, hsign, mul_one, mul_assoc, hpow]
