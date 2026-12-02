import OMAStatements.S_mo_209368

theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n hn1 _
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · decide
  · let edges : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p => p.1.val + 1 = p.2.val
    let adjPairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun q => q.1.val + 1 = q.2.val ∨ q.2.val + 1 = q.1.val
    have hedges_card : edges.card = n - 1 := by
      let f : Fin (n - 1) → Fin n × Fin n := fun i =>
        (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      have himg : edges = Finset.univ.image f := by
        ext ⟨a, b⟩
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro h
          refine ⟨⟨a.val, by omega⟩, ?_⟩
          ext <;> simp [h]
        · rintro ⟨i, hi⟩
          have h1 := congr_arg (fun p : Fin n × Fin n => p.1.val) hi
          have h2 := congr_arg (fun p : Fin n × Fin n => p.2.val) hi
          simp at h1 h2
          omega
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have h1 := congr_arg (fun p : Fin n × Fin n => p.1.val) hij
        exact Fin.ext (by simpa [f] using h1)
    have hadj_card : adjPairs.card = 2 * (n - 1) := by
      let edgesRev : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun q => q.2.val + 1 = q.1.val
      have hunion : adjPairs = edges ∪ edgesRev := by
        ext q
        simp [adjPairs, edges, edgesRev]
      have hdisj : Disjoint edges edgesRev := by
        rw [Finset.disjoint_filter]
        intro q _ h1 h2
        omega
      have hrev_card : edgesRev.card = edges.card := by
        have hswap : edgesRev = edges.image Prod.swap := by
          ext ⟨a, b⟩
          simp [edgesRev, edges]
        rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hrev_card, hedges_card]
      omega
    have hpair_count : ∀ a b c d : Fin n, a ≠ b → c ≠ d →
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = c ∧ σ b = d).card =
          Nat.factorial (n - 2) := by
      intro a b c d hab hcd
      let τ1 : Equiv.Perm (Fin n) := Equiv.swap a c
      let b' : Fin n := τ1 b
      have hb'c : b' ≠ c := by
        intro h
        apply hab
        have := congr_arg τ1.symm h
        simpa [b', τ1] using this.symm
      let τ : Equiv.Perm (Fin n) := τ1.trans (Equiv.swap b' d)
      have hτa : τ a = c := by
        simp [τ, τ1, Equiv.swap_apply_of_ne_of_ne hb'c.symm hcd]
      have hτb : τ b = d := by
        simp [τ, τ1, b']
      let S1 := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = c ∧ σ b = d
      let S2 := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = a ∧ σ b = b
      have hcard12 : S1.card = S2.card := by
        refine Finset.card_bij (fun σ _ => σ.trans τ.symm) ?_ ?_ ?_
        · intro σ hσ
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          exact ⟨by simp [hσ.1, ← hτa], by simp [hσ.2, ← hτb]⟩
        · intro σ1 _ σ2 _ h
          ext x
          have hx := congr_arg (fun e : Equiv.Perm (Fin n) => τ (e x)) h
          exact congrArg Fin.val (by simpa using hx : σ1 x = σ2 x)
        · intro σ hσ
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          refine ⟨σ.trans τ, ⟨by simp [hσ.1, hτa], by simp [hσ.2, hτb]⟩, ?_⟩
          ext x; simp
      let P := {x : Fin n // x ≠ a ∧ x ≠ b}
      have hPcard : Fintype.card P = n - 2 := by
        have hset : (Finset.univ.filter fun x : Fin n => x ≠ a ∧ x ≠ b) =
            (Finset.univ.erase a).erase b := by
          ext x
          simp [and_comm]
        rw [Fintype.card_subtype, hset,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        omega
      have hcard2P : S2.card = Fintype.card (Equiv.Perm P) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun σ (hσ : σ ∈ S2) =>
            { toFun := fun x => ⟨σ x.1, by
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                exact ⟨fun h => x.2.1 (σ.injective (h.trans hσ.1.symm)),
                       fun h => x.2.2 (σ.injective (h.trans hσ.2.symm))⟩⟩
              invFun := fun x => ⟨σ.symm x.1, by
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                exact ⟨fun h => x.2.1 (by simpa [hσ.1] using congr_arg σ h),
                       fun h => x.2.2 (by simpa [hσ.2] using congr_arg σ h)⟩⟩
              left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
              right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) })
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro σ1 h1 σ2 h2 heq
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          ext x
          by_cases hxa : x = a
          · subst hxa; rw [h1.1, h2.1]
          · by_cases hxb : x = b
            · subst hxb; rw [h1.2, h2.2]
            · have hx := congr_arg (fun π : Equiv.Perm P => (π ⟨x, hxa, hxb⟩).1) heq
              exact congrArg Fin.val (by simpa using hx : σ1 x = σ2 x)
        · intro π _
          let σ : Equiv.Perm (Fin n) :=
            { toFun := fun x => if h : x ≠ a ∧ x ≠ b then (π ⟨x, h⟩).1 else x
              invFun := fun x => if h : x ≠ a ∧ x ≠ b then (π.symm ⟨x, h⟩).1 else x
              left_inv := fun x => by
                by_cases h : x ≠ a ∧ x ≠ b
                · simp [h, (π ⟨x, h⟩).2]
                · simp [h]
              right_inv := fun x => by
                by_cases h : x ≠ a ∧ x ≠ b
                · simp [h, (π.symm ⟨x, h⟩).2]
                · simp [h] }
          have hσ : σ ∈ S2 := by
            simp [S2, σ]
          refine ⟨σ, hσ, ?_⟩
          ext ⟨x, hx⟩
          simp [σ, hx]
      rw [hcard12, hcard2P, Fintype.card_perm, hPcard]
    have hswap : ∑ σ : Equiv.Perm (Fin n), OMA.S_mo_209368.preserved σ =
        ∑ p ∈ edges, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val).card := by
      simp only [OMA.S_mo_209368.preserved, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1.val + 1 = p.2.val
      · simp [edges, hp]
      · simp [edges, hp]
    rw [hswap]
    have hinner : ∀ p ∈ edges,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val).card =
        2 * (n - 1) * Nat.factorial (n - 2) := by
      intro p hp
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hpne : p.1 ≠ p.2 := fun h => by rw [h] at hp; omega
      have hbi : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val) =
          adjPairs.biUnion (fun q => Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            σ p.1 = q.1 ∧ σ p.2 = q.2) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, adjPairs]
        constructor
        · intro h
          exact ⟨(σ p.1, σ p.2), h, rfl, rfl⟩
        · rintro ⟨q, hq, h1, h2⟩
          rw [h1, h2]
          exact hq
      have hpw : (adjPairs : Set (Fin n × Fin n)).PairwiseDisjoint
          (fun q => Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            σ p.1 = q.1 ∧ σ p.2 = q.2) := by
        intro q1 _ q2 _ hne
        rw [Function.onFun, Finset.disjoint_filter]
        intro σ _ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
        exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
      rw [hbi, Finset.card_biUnion hpw]
      have hconst : ∑ q ∈ adjPairs,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ p.1 = q.1 ∧ σ p.2 = q.2).card =
          ∑ _q ∈ adjPairs, Nat.factorial (n - 2) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp only [adjPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqne : q.1 ≠ q.2 := fun h => by rw [h] at hq; omega
        exact hpair_count p.1 p.2 q.1 q.2 hpne hqne
      rw [hconst, Finset.sum_const, smul_eq_mul, hadj_card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hedges_card]
    have hfac : (n - 1) * Nat.factorial (n - 2) = Nat.factorial (n - 1) := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    calc (n - 1) * (2 * (n - 1) * Nat.factorial (n - 2))
        = 2 * (n - 1) * ((n - 1) * Nat.factorial (n - 2)) := by ring
      _ = 2 * (n - 1) * Nat.factorial (n - 1) := by rw [hfac]
