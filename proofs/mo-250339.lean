import OMAStatements.S_mo_250339

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have htend := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨k, hk⟩ := (htend.eventually (Filter.eventually_ge_atTop (2 * a))).exists
  have hsq : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm4 : m < 4
      · have hm3 : m = 3 := by omega
        subst hm3
        norm_num
      · have hih := ih (by omega)
        rw [pow_succ]
        nlinarith
  let N : ℕ := max k 4
  have hdom : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hdom
  have hki : k * (i + N) ≤ 2 ^ (i + N) := by
    have h1 : k * (i + N) ≤ (i + N) * (i + N) := Nat.mul_le_mul_right (i + N) (le_trans (le_max_left k 4) (Nat.le_add_left N i))
    exact le_trans h1 (hsq (i + N) (le_trans (le_max_right k 4) (Nat.le_add_left N i)))
  have hpow : b ^ (k * (i + N)) ≤ b ^ (2 ^ (i + N)) :=
    pow_le_pow_right₀ hb.le hki
  have hinv : (1 / b) ^ (2 ^ (i + N)) ≤ (1 / b ^ k) ^ (i + N) := by
    rw [one_div_pow, one_div_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have ha_le : a / b ^ k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc a ^ (i + N) * (1 / b) ^ (2 ^ (i + N))
      ≤ a ^ (i + N) * (1 / b ^ k) ^ (i + N) := by
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (a / b ^ k) ^ (i + N) := by
        rw [← mul_pow, mul_one_div]
    _ ≤ (1 / 2 : ℝ) ^ (i + N) :=
        pow_le_pow_left₀ (by positivity) ha_le (i + N)
