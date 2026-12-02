import OMAStatements.S_mo_422539

open MvPolynomial OMA.S_mo_422539

theorem OMA.solution : type_of% @OMA.S_mo_422539.main := by
  intro a
  have hinv : ∀ n, bind₁ (triangular a) (triangular a n) = X n := by
    intro n
    cases n with
    | zero => simp [triangular]
    | succ n => simp [triangular, map_sub, map_mul, map_pow]
  refine ⟨hinv, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      refine ⟨by simp [triangular, totalDegree_X], ?_, ?_⟩
      · intro j hj
        simp [triangular, vars_X] at hj
        omega
      · simpa [triangular] using (isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0)
    | succ n =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [triangular]
        refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
        · refine le_trans (totalDegree_mul _ _) ?_
          rw [totalDegree_C, zero_add]
          refine le_trans (totalDegree_pow _ _) ?_
          simp [totalDegree_X]
        · simp [totalDegree_X]
      · intro j hj
        simp only [triangular] at hj
        have hsub := vars_sub_subset (p := C (a n) * X 0 ^ (n + 2)) (q := X (n + 1)) hj
        rcases Finset.mem_union.mp hsub with h1 | h2
        · have hm := vars_mul (C (a n)) (X 0 ^ (n + 2)) h1
          rcases Finset.mem_union.mp hm with hc | hp
          · simp [vars_C] at hc
          · have hx := vars_pow (X 0 : MvPolynomial ℕ ℂ) (n + 2) hp
            simp [vars_X] at hx
            omega
        · simp [vars_X] at h2
          omega
      · simp only [triangular]
        have h1 : IsWeightedHomogeneous (fun j : ℕ => j + 1)
            (C (a n) * (X 0 : MvPolynomial ℕ ℂ) ^ (n + 2)) (n + 2) := by
          simpa using (isWeightedHomogeneous_C (fun j : ℕ => j + 1) (a n)).mul
            ((isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0).pow (n + 2))
        have h2 : IsWeightedHomogeneous (fun j : ℕ => j + 1)
            (X (n + 1) : MvPolynomial ℕ ℂ) (n + 2) :=
          isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) (n + 1)
        exact h1.sub h2
  · intro n heq
    have hc := congr_arg (MvPolynomial.coeff (Finsupp.single (n + 1) 1)) heq
    simp only [triangular, coeff_sub, coeff_C_mul, coeff_X] at hc
    have hpow : MvPolynomial.coeff (Finsupp.single (n + 1) 1) ((X 0 : MvPolynomial ℕ ℂ) ^ (n + 2)) = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial, if_neg]
      intro hne
      have h0 := congr_arg (fun f : ℕ →₀ ℕ => f 0) hne
      simp at h0
    rw [hpow, mul_zero, zero_sub] at hc
    norm_num at hc
  · intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, hinv i]
