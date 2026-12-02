import OMAStatements.S_mo_467955

private lemma greedy_steps {X : Type} [Fintype X] [DecidableEq X] (𝓕 : Finset (Finset X))
    (h𝓕 : ∀ Y : Finset X, ∃ F ∈ 𝓕, Y.card ≤ 100 * (F ∩ Y).card) :
    ∀ k (Y : Finset X), ∃ T ⊆ 𝓕, ∃ Y' ⊆ Y, (∀ x ∈ Y \ Y', ∃ F ∈ T, x ∈ F) ∧
      T.card ≤ k ∧ 100 ^ k * Y'.card ≤ 99 ^ k * Y.card := by
  intro k
  induction k with
  | zero => intro Y; exact ⟨∅, Finset.empty_subset _, Y, Finset.Subset.rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    intro Y
    obtain ⟨F, hF, hFY⟩ := h𝓕 Y
    obtain ⟨T, hT, Y', hY', hcov, hcard, hbound⟩ := ih (Y \ F)
    refine ⟨insert F T, Finset.insert_subset hF hT, Y', hY'.trans Finset.sdiff_subset, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxF : x ∈ F
      · exact ⟨F, Finset.mem_insert_self _ _, hxF⟩
      · obtain ⟨G, hG, hxG⟩ := hcov x (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxF⟩, hx.2⟩)
        exact ⟨G, Finset.mem_insert_of_mem hG, hxG⟩
    · exact le_trans (Finset.card_insert_le _ _) (by omega)
    · have hsdiff : (Y \ F).card + (F ∩ Y).card = Y.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Y F
      have h1 : 100 * (Y \ F).card ≤ 99 * Y.card := by omega
      calc 100 ^ (k + 1) * Y'.card = 100 * (100 ^ k * Y'.card) := by ring
        _ ≤ 100 * (99 ^ k * (Y \ F).card) := Nat.mul_le_mul_left 100 hbound
        _ = 99 ^ k * (100 * (Y \ F).card) := by ring
        _ ≤ 99 ^ k * (99 * Y.card) := Nat.mul_le_mul_left _ h1
        _ = 99 ^ (k + 1) * Y.card := by ring

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨70, fun X _ _ 𝓕 h𝓕 => ?_⟩
  suffices h : ∀ n (Y : Finset X), Y.card ≤ n →
      ∃ T ⊆ 𝓕, (∀ x ∈ Y, ∃ F ∈ T, x ∈ F) ∧ T.card ≤ 70 * (Nat.log 2 Y.card + 1) by
    obtain ⟨T, hT, hcov, hcard⟩ := h (Fintype.card X) Finset.univ (by simp)
    exact ⟨T, hT, fun x => hcov x (Finset.mem_univ x), by simpa using hcard⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hYn
    by_cases hY0 : Y.card = 0
    · exact ⟨∅, Finset.empty_subset _, fun x hx => by simp [Finset.card_eq_zero.mp hY0] at hx, by simp⟩
    · by_cases hY1 : Y.card = 1
      · obtain ⟨T, hT, Y', hY', hcov, hcard, hbound⟩ := greedy_steps 𝓕 h𝓕 1 Y
        have hY'0 : Y'.card = 0 := by omega
        exact ⟨T, hT, fun x hx => hcov x (Finset.mem_sdiff.mpr ⟨hx, by simp [Finset.card_eq_zero.mp hY'0]⟩),
          by omega⟩
      · obtain ⟨T₁, hT₁, Y', hY', hcov₁, hcard₁, hbound⟩ := greedy_steps 𝓕 h𝓕 70 Y
        have h70 : 2 * 99 ^ 70 ≤ 100 ^ 70 := by norm_num
        have hhalf : 2 * Y'.card ≤ Y.card := by
          have : 100 ^ 70 * (2 * Y'.card) ≤ 100 ^ 70 * Y.card := by
            calc 100 ^ 70 * (2 * Y'.card) = 2 * (100 ^ 70 * Y'.card) := by ring
              _ ≤ 2 * (99 ^ 70 * Y.card) := Nat.mul_le_mul_left 2 hbound
              _ = (2 * 99 ^ 70) * Y.card := by ring
              _ ≤ 100 ^ 70 * Y.card := Nat.mul_le_mul_right _ h70
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        obtain ⟨T₂, hT₂, hcov₂, hcard₂⟩ := ih Y'.card (by omega) Y' le_rfl
        refine ⟨T₁ ∪ T₂, Finset.union_subset hT₁ hT₂, ?_, ?_⟩
        · intro x hx
          by_cases hx' : x ∈ Y'
          · obtain ⟨F, hF, hxF⟩ := hcov₂ x hx'; exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
          · obtain ⟨F, hF, hxF⟩ := hcov₁ x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
            exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
        · have hlog : Nat.log 2 Y'.card + 1 ≤ Nat.log 2 Y.card := by
            by_cases h0 : Y'.card = 0
            · rw [h0, Nat.log_zero_right]
              have : 1 ≤ Nat.log 2 Y.card := Nat.le_log_of_pow_le (by omega) (by omega)
              omega
            · exact Nat.add_one_le_iff.mpr (by
                have hle : 2 ^ (Nat.log 2 Y'.card + 1) ≤ Y.card := by
                  calc 2 ^ (Nat.log 2 Y'.card + 1) = 2 * 2 ^ Nat.log 2 Y'.card := by ring
                    _ ≤ 2 * Y'.card := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h0)
                    _ ≤ Y.card := hhalf
                exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_log_of_pow_le (by omega) hle))
          have hu := Finset.card_union_le T₁ T₂
          omega
