import OMAStatements.S_mo_483166

theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  intro μ₀ hadd huniv hfin h01 A
  unfold OMA.S_mo_483166.mu
  have hsum_full : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) (1 / 2) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hg' := hg.mul_left ((1 / 2 : ℝ) ^ 2)
    have hfun : (fun n : ℕ => (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) =
        (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) := by
      ext n
      rw [pow_add, mul_comm]
    have hval : (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2)⁻¹ = 1 / 2 := by norm_num
    rwa [hfun, hval] at hg'
  have hs_full : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) := hsum_full.summable
  have hs_ind : Summable (fun n : ℕ => A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)) := by
    apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs_full
    · by_cases h : n + 1 ∈ A <;> simp [h] <;> positivity
    · by_cases h : n + 1 ∈ A <;> simp [h] <;> positivity
  rcases h01 A with hA0 | hA1
  · rw [hA0, zero_div, zero_add]
    have hAc1 : μ₀ Aᶜ = 1 := by
      have := hadd A Aᶜ disjoint_compl_right
      rw [Set.union_compl_self, huniv, hA0, zero_add] at this
      exact this.symm
    have hAc_inf : ¬ Aᶜ.Finite := fun hf => by linarith [hfin Aᶜ hf]
    have hex : ∃ m ∈ Aᶜ, 1 ≤ m := by
      by_contra h
      push Not at h
      apply hAc_inf
      exact (Set.finite_singleton 0).subset fun m hm => by
        simp only [Set.mem_singleton_iff]
        have := h m hm
        omega
    obtain ⟨m, hm, hm1⟩ := hex
    have hlt : (∑' n : ℕ, A.indicator (fun k => (1 / 2 : ℝ) ^ (k + 1)) (n + 1)) <
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) := by
      apply Summable.tsum_lt_tsum (i := m - 1) _ _ hs_ind hs_full
      · intro n
        by_cases h : n + 1 ∈ A <;> simp [h] <;> positivity
      · have hmk : m - 1 + 1 = m := by omega
        have hnot : m ∉ A := hm
        rw [hmk]
        simp only [Set.indicator, if_neg hnot]
        positivity
    rw [hsum_full.tsum_eq] at hlt
    exact hlt.ne
  · rw [hA1]
    have hA_inf : ¬ A.Finite := fun hf => by linarith [hfin A hf]
    have hex : ∃ m ∈ A, 1 ≤ m := by
      by_contra h
      push Not at h
      apply hA_inf
      exact (Set.finite_singleton 0).subset fun m hm => by
        simp only [Set.mem_singleton_iff]
        have := h m hm
        omega
    obtain ⟨m, hm, hm1⟩ := hex
    have hpos : 0 < ∑' n : ℕ, A.indicator (fun k => (1 / 2 : ℝ) ^ (k + 1)) (n + 1) := by
      have hmk : m - 1 + 1 = m := by omega
      have hle : A.indicator (fun k => (1 / 2 : ℝ) ^ (k + 1)) (m - 1 + 1) ≤
          ∑' n : ℕ, A.indicator (fun k => (1 / 2 : ℝ) ^ (k + 1)) (n + 1) :=
        hs_ind.le_tsum (m - 1) fun n _ => by
          by_cases h : n + 1 ∈ A <;> simp [h] <;> positivity
      rw [hmk, Set.indicator_of_mem hm] at hle
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith
    linarith
