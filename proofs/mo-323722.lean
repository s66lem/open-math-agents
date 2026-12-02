import OMAStatements.S_mo_323722

theorem OMA.solution : type_of% @OMA.S_mo_323722.main := by
  intro n hn m
  constructor
  · rintro ⟨s, rfl, hle, hsum⟩
    constructor
    · by_contra hm0
      have hcard0 : Multiset.card s = 0 := by omega
      have hs0 : s = 0 := Multiset.card_eq_zero.mp hcard0
      rw [hs0] at hsum
      simp at hsum
      omega
    · have hsum_ge : (Multiset.card s : ℤ) ≤ (s.map (fun d : ℤ × ℤ => d.2 - d.1 + 1)).sum := by
        revert hle
        clear hsum
        induction s using Multiset.induction_on with
        | empty =>
          intro _
          simp
        | cons a t ih =>
          intro hle
          have ha : a.1 ≤ a.2 := hle a (Multiset.mem_cons_self a t)
          have ht := ih (fun d hd => hle d (Multiset.mem_cons_of_mem hd))
          simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
            Multiset.sum_cons]
          linarith
      rw [hsum] at hsum_ge
      exact_mod_cast hsum_ge
  · rintro ⟨hm1, hmn⟩
    refine ⟨((0 : ℤ), ((n - m : ℕ) : ℤ)) ::ₘ Multiset.replicate (m - 1) ((0 : ℤ), (0 : ℤ)), ?_, ?_, ?_⟩
    · simp only [Multiset.card_cons, Multiset.card_replicate]
      omega
    · intro d hd
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, sub_zero, zero_add, nsmul_eq_mul, mul_one]
      have hcast : ((n - m : ℕ) : ℤ) + 1 + ((m - 1 : ℕ) : ℤ) = (n : ℤ) := by
        have : (n - m) + 1 + (m - 1) = n := by omega
        exact_mod_cast this
      exact hcast
