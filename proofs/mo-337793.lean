import OMAStatements.S_mo_337793

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    unfold Real.goldenRatio; nlinarith [hsq5]
  have hpsi2 : Real.goldenConj ^ 2 = Real.goldenConj + 1 := by
    unfold Real.goldenConj; nlinarith [hsq5]
  have hbinet : ∀ m : ℕ, (Nat.fib m : ℝ) * Real.sqrt 5 =
      Real.goldenRatio ^ m - Real.goldenConj ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 => simp
      | 1 =>
        simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one,
          Real.goldenRatio, Real.goldenConj]
        ring
      | m + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih m (by omega), ih (m + 1) (by omega)]
        have h1 : Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
          calc Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
            _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [hphi2]
            _ = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by ring
        have h2 : Real.goldenConj ^ (m + 2) = Real.goldenConj ^ (m + 1) + Real.goldenConj ^ m := by
          calc Real.goldenConj ^ (m + 2) = Real.goldenConj ^ m * Real.goldenConj ^ 2 := by ring
            _ = Real.goldenConj ^ m * (Real.goldenConj + 1) := by rw [hpsi2]
            _ = Real.goldenConj ^ (m + 1) + Real.goldenConj ^ m := by ring
        linarith
  have heven : ∀ n : ℕ, Even (Nat.fib (3 * n)) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rcases ih with ⟨k, hk⟩
      have h3 : Nat.fib (3 * (n + 1)) = 2 * Nat.fib (3 * n + 1) + Nat.fib (3 * n) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega, Nat.fib_add_two,
          show 3 * n + 1 + 1 = 3 * n + 2 by omega, Nat.fib_add_two]
        ring
      exact ⟨Nat.fib (3 * n + 1) + k, by omega⟩
  have hcos_eq : ∀ n : ℕ,
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
        Real.cos (Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)) := by
    intro n
    rcases heven n with ⟨k, hk⟩
    have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
    have harg : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
        Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℕ) * (2 * Real.pi) := by
      have hb := hbinet (3 * n)
      have hfk : (Nat.fib (3 * n) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : Nat.fib (3 * n) = 2 * k)
      rw [hfk] at hb
      field_simp [hsqrt_ne]
      nlinarith [hb]
    rw [harg, Real.cos_add_nat_mul_two_pi]
  simp_rw [hcos_eq]
  have hpsi_abs : |Real.goldenConj ^ 3| < 1 := by
    have hlt : |Real.goldenConj| < 1 := by
      unfold Real.goldenConj
      rw [abs_lt]
      have hs1 : (2 : ℝ) < Real.sqrt 5 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
      have hs2 : Real.sqrt 5 < 3 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
      constructor <;> linarith
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hlt (by norm_num)
  have hpow : Filter.Tendsto (fun n : ℕ => Real.goldenConj ^ (3 * n)) Filter.atTop (nhds 0) := by
    simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one hpsi_abs
  have hmul_tend : Filter.Tendsto
      (fun n : ℕ => Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul (Real.pi / Real.sqrt 5)
  have hc : Filter.Tendsto
      (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)))
      Filter.atTop (nhds (Real.cos 0)) :=
    (Real.continuous_cos.tendsto 0).comp hmul_tend
  rwa [Real.cos_zero] at hc
