import OMAStatements.S_mo_378402

theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hcop_qn hodd hperf hndvd
  have hcop : Nat.Coprime (q ^ k) (n ^ 2) := (hcop_qn.pow_left k).pow_right 2
  have hmul : ArithmeticFunction.sigma 1 (q ^ k) * ArithmeticFunction.sigma 1 (n ^ 2) =
      2 * (q ^ k * n ^ 2) := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hperf]
  have hsig_qk : ArithmeticFunction.sigma 1 (q ^ k) = ∑ i ∈ Finset.range (k + 1), q ^ i := by
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
    simp
  have hmod4 : ArithmeticFunction.sigma 1 (q ^ k) % 4 = 2 := by
    rw [hsig_qk, Finset.sum_nat_mod]
    have h1 (i : ℕ) : q ^ i % 4 = 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, Nat.mul_mod, ih, hq4] <;> decide
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have h2dvd : 2 ∣ ArithmeticFunction.sigma 1 (q ^ k) := by omega
  have hhalf_eq : 2 * (ArithmeticFunction.sigma 1 (q ^ k) / 2) = ArithmeticFunction.sigma 1 (q ^ k) :=
    Nat.mul_div_cancel' h2dvd
  have hmul2 : (ArithmeticFunction.sigma 1 (q ^ k) / 2) * ArithmeticFunction.sigma 1 (n ^ 2) =
      q ^ k * n ^ 2 := by
    have h := hmul
    rw [← hhalf_eq, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h
  have hodd_sn : Odd (ArithmeticFunction.sigma 1 (n ^ 2)) := by
    have hprod : Odd ((ArithmeticFunction.sigma 1 (q ^ k) / 2) * ArithmeticFunction.sigma 1 (n ^ 2)) := by
      rw [hmul2]; exact hodd
    exact (Nat.odd_mul.mp hprod).2
  have hcop_q : Nat.Coprime (ArithmeticFunction.sigma 1 (q ^ k)) q := by
    rw [hsig_qk, Finset.sum_range_succ']
    simp only [pow_zero]
    have hdvd : q ∣ ∑ i ∈ Finset.range k, q ^ (i + 1) := by
      apply Finset.dvd_sum
      intro i _
      exact dvd_pow_self q (Nat.succ_ne_zero i)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.coprime_comm]
    simpa [mul_comm, add_comm] using (Nat.coprime_mul_right_add_right q 1 t).mpr (Nat.coprime_one_right q)
  have hcop_half_qk : Nat.Coprime (ArithmeticFunction.sigma 1 (q ^ k) / 2) (q ^ k) := by
    have h1 : Nat.Coprime (ArithmeticFunction.sigma 1 (q ^ k) / 2) q := by
      have := hcop_q
      rw [← hhalf_eq] at this
      exact (Nat.coprime_mul_iff_left.mp this).2
    exact h1.pow_right k
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hodd
  obtain ⟨m, hm⟩ := hndvd
  have hmul3 : (ArithmeticFunction.sigma 1 (q ^ k) / 2) * m = q ^ k * n := by
    have h := hmul2
    rw [hm, sq, ← mul_assoc, ← mul_assoc] at h
    have h' : (ArithmeticFunction.sigma 1 (q ^ k) / 2 * m) * n = (q ^ k * n) * n := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0) h'
  have hdvd_n : ArithmeticFunction.sigma 1 (q ^ k) / 2 ∣ n := by
    have hdvd_prod : ArithmeticFunction.sigma 1 (q ^ k) / 2 ∣ q ^ k * n := ⟨m, hmul3.symm⟩
    exact hcop_half_qk.dvd_of_dvd_mul_left hdvd_prod
  have hdvd_sn : ArithmeticFunction.sigma 1 (q ^ k) / 2 ∣ ArithmeticFunction.sigma 1 (n ^ 2) :=
    dvd_trans hdvd_n ⟨m, hm⟩
  have hcop2 : Nat.Coprime 2 (ArithmeticFunction.sigma 1 (n ^ 2)) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.odd_iff.mp hodd_sn |> fun h => by omega)
  conv_lhs => rw [← hhalf_eq]
  rw [hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left hdvd_sn]
