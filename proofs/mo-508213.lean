import OMAStatements.S_mo_508213

theorem OMA.solution : type_of% @OMA.S_mo_508213.main := by
  have hrec : ∀ (l : List ℤ) (k : ℕ), 1 ≤ k →
      OMA.S_mo_508213.partialAlt l (k + 1) = l.getD k 0 - OMA.S_mo_508213.partialAlt l k := by
    intro l k hk
    unfold OMA.S_mo_508213.partialAlt
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hneg : ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * l.getD (j - 1) 0 =
        -∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * l.getD (j - 1) 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hneg]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
    ring
  have hpart1 : ∀ l : List ℤ, (∀ x ∈ l, 0 < x) → OMA.S_mo_508213.Valid l →
      ∀ i, i < l.length → l.getD i 0 = 1 → i = 0 ∨ i = l.length - 1 := by
    intro l _ hval i hi hget
    by_contra hne
    push Not at hne
    have h1 : 1 ≤ i := by omega
    have h2 : i ≤ l.length - 1 := by omega
    have h3 : i + 1 ≤ l.length - 1 := by omega
    have hp1 : 0 < OMA.S_mo_508213.partialAlt l i := hval.2 i h1 h2
    have hp2 : 0 < OMA.S_mo_508213.partialAlt l (i + 1) := hval.2 (i + 1) (by omega) h3
    rw [hrec l i h1, hget] at hp2
    omega
  refine ⟨hpart1, ?_⟩
  rintro ⟨l, hperm, hval⟩
  have hpos : ∀ x ∈ l, 0 < x := by
    intro x hx
    rw [hperm.mem_iff] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hlen : l.length = 6 := hperm.length_eq
  have hcnt : l.count 1 = 4 := by simpa using hperm.count_eq 1
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  have ha1 : a1 ≠ 1 := fun h => by
    have := hpart1 [a0, a1, a2, a3, a4, a5] hpos hval 1 (by simp) (by simpa using h)
    simp at this
  have ha2 : a2 ≠ 1 := fun h => by
    have := hpart1 [a0, a1, a2, a3, a4, a5] hpos hval 2 (by simp) (by simpa using h)
    simp at this
  have ha3 : a3 ≠ 1 := fun h => by
    have := hpart1 [a0, a1, a2, a3, a4, a5] hpos hval 3 (by simp) (by simpa using h)
    simp at this
  have ha4 : a4 ≠ 1 := fun h => by
    have := hpart1 [a0, a1, a2, a3, a4, a5] hpos hval 4 (by simp) (by simpa using h)
    simp at this
  simp only [List.count_cons, List.count_nil, beq_iff_eq, ha1, ha2, ha3, ha4, ↓reduceIte] at hcnt
  split_ifs at hcnt <;> omega
