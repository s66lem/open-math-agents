import OMAStatements.S_mo_94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have h1 : ∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      have hterm : (1 - (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (1 : ℕ)) = (2 : ℝ)⁻¹ ^ (k + 1) := by ring
      rw [hterm, ← pow_add]
      congr 1
      have heven : 2 ∣ k * (k + 1) := by
        rcases Nat.even_mul_succ_self k with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      rcases heven with ⟨m, hm⟩
      have hm2 : (k + 1) * (k + 1 + 1) = 2 * (m + k + 1) := by nlinarith
      rw [hm, hm2]
      omega
  refine ⟨h1, ?_⟩
  have hfun : (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
      fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := funext h1
  rw [hfun]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_geometric_two
  rw [one_div]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  by_cases hk : k = 0
  · subst hk; norm_num
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul_left k (by omega)
