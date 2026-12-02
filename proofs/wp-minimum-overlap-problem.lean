import OMAStatements.S_wp_minimum_overlap_problem

open OMA.S_wp_minimum_overlap_problem

theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  constructor
  · exact ⟨{0, 1, 3, 7}, by decide, by decide⟩
  · intro A hA
    simp only [halves, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    by_contra h
    push Not at h
    have hsum_le : ∑ k : Fin 15, overlap A k ≤ 15 := by
      calc ∑ k : Fin 15, overlap A k ≤ ∑ _k : Fin 15, 1 :=
            Finset.sum_le_sum fun k _ => Nat.le_of_lt_succ (h k)
        _ = 15 := by simp
    have hsum_eq : ∑ k : Fin 15, overlap A k = (A ×ˢ (Finset.univ \ A)).card := by
      simp only [overlap]
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product, Finset.mem_sdiff]
        constructor
        · rintro ⟨_, hp, _⟩; exact hp
        · intro hp
          have h1 : p.1.val < 8 := p.1.isLt
          have h2 : p.2.val < 8 := p.2.isLt
          refine ⟨⟨p.1.val + 7 - p.2.val, by omega⟩, hp, ?_⟩
          dsimp only
          omega
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        apply hne
        ext
        omega
    have hcard : (A ×ˢ (Finset.univ \ A)).card = 16 := by
      rw [Finset.card_product, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hA]
    omega
