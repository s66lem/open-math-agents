import OMAStatements.S_mo_475212

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  have hnil : ∃ N : ℕ, nilradical R ^ N = ⊥ := by
    rcases hfg with ⟨S, hS⟩
    have hsub : ∀ x ∈ S, IsNilpotent x := by
      intro x hx
      have : x ∈ nilradical R := by
        rw [← hS]
        exact Ideal.subset_span hx
      exact this
    suffices ∀ T : Finset R, (∀ x ∈ T, IsNilpotent x) →
        ∃ N : ℕ, (Ideal.span (T : Set R)) ^ N = ⊥ by
      obtain ⟨N, hN⟩ := this S hsub
      exact ⟨N, by rwa [hS] at hN⟩
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, by simp⟩
    | @insert a T ha ih =>
      intro hall
      obtain ⟨k, hk⟩ := hall a (Finset.mem_insert_self a T)
      obtain ⟨M, hM⟩ := ih (fun x hx => hall x (Finset.mem_insert_of_mem hx))
      refine ⟨k + M, ?_⟩
      rw [Finset.coe_insert, Ideal.span_insert, ← Submodule.add_eq_sup, add_pow]
      change ∑ i ∈ Finset.range (k + M + 1), _ = (0 : Ideal R)
      refine Finset.sum_eq_zero ?_
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hik : k ≤ i
      · have ha0 : (Ideal.span ({a} : Set R)) ^ i = 0 := by
          change (Ideal.span ({a} : Set R)) ^ i = ⊥
          rw [Ideal.span_singleton_pow, eq_bot_iff, Ideal.span_singleton_le_iff_mem,
              Submodule.mem_bot]
          have : a ^ i = a ^ k * a ^ (i - k) := by rw [← pow_add, Nat.add_sub_of_le hik]
          rw [this, hk, zero_mul]
        rw [ha0, zero_mul, zero_mul]
      · have hMle : M ≤ k + M - i := by omega
        have hT0 : (Ideal.span (T : Set R)) ^ (k + M - i) = 0 := by
          have : (Ideal.span (T : Set R)) ^ (k + M - i) =
              (Ideal.span (T : Set R)) ^ M * (Ideal.span (T : Set R)) ^ (k + M - i - M) := by
            rw [← pow_add, Nat.add_sub_of_le hMle]
          rw [this, hM]
          exact zero_mul _
        rw [hT0, mul_zero, zero_mul]
  refine ⟨hnil, ?_⟩
  rcases hnil with ⟨N, hN⟩
  haveI : IsHausdorff (nilradical R) R := by
    refine ⟨fun x hx => ?_⟩
    have h := hx N
    rw [hN, Submodule.bot_smul] at h
    have hsub : x - 0 ∈ (⊥ : Submodule R R) := SModEq.sub_mem.mp h
    rw [sub_zero, Submodule.mem_bot] at hsub
    exact hsub
  haveI : IsPrecomplete (nilradical R) R := by
    refine ⟨fun f hf => ⟨f N, fun n => ?_⟩⟩
    by_cases hn : n ≤ N
    · exact hf hn
    · have hNn : N ≤ n := le_of_not_ge hn
      have hfn := hf hNn
      rw [hN, Submodule.bot_smul] at hfn
      have heq : f N = f n := by
        have hsub : f N - f n ∈ (⊥ : Submodule R R) := SModEq.sub_mem.mp hfn
        rw [Submodule.mem_bot] at hsub
        exact sub_eq_zero.mp hsub
      rw [heq]
  exact {}
