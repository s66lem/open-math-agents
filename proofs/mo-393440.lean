import OMAStatements.S_mo_393440

open OMA.S_mo_393440

private lemma card_subsets_le_tri (m n : ℕ) (s : Fin n → Fin m) :
    (subsets s).card ≤
      (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image
        fun p : ℕ × ℕ => if p.1 = p.2 then (0, 0) else p).card := by
  unfold subsets
  have hfactor :
      (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image fun p =>
          Finset.univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a) =
      ((((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image
          fun p : ℕ × ℕ => if p.1 = p.2 then (0, 0) else p).image fun p =>
          Finset.univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun p _ => ?_
    simp only [Function.comp_apply]
    split_ifs with heq
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, h1, h2, _⟩; omega
      · rintro ⟨k, _, h2, _⟩; omega
    · rfl
  rw [hfactor]
  exact Finset.card_image_le

theorem OMA.solution : type_of% @OMA.S_mo_393440.main := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rw [best, Finset.sup_le_iff]
      intro s _
      have hle := card_subsets_le_tri 3 3 s
      have h7 : (((Finset.range (3 + 1) ×ˢ Finset.range (3 + 1)).filter fun p => p.1 ≤ p.2).image
          fun p : ℕ × ℕ => if p.1 = p.2 then (0, 0) else p).card = 7 := by decide
      exact hle.trans_eq h7
    · have hid : (subsets (id : Fin 3 → Fin 3)).card = 7 := by decide
      rw [← hid, best]
      exact Finset.le_sup (f := fun s => (subsets s).card) (by simp)
  · apply le_antisymm
    · rw [best, Finset.sup_le_iff]
      intro s _
      have hle : (subsets s).card ≤ (Finset.univ : Finset (Finset (Fin 3))).card :=
        Finset.card_le_univ _
      have h8 : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
      omega
    · let s0 : Fin 4 → Fin 3 := ![0, 1, 2, 0]
      have hs0 : (subsets s0).card = 8 := by decide
      have hmem : s0 ∈ Finset.univ.filter (fun s : Fin 4 → Fin 3 => ∀ a : Fin 3, ∃ k, s k = a) := by
        decide
      rw [← hs0, best]
      exact Finset.le_sup (f := fun s => (subsets s).card) hmem
  · apply le_antisymm
    · rw [best, Finset.sup_le_iff]
      intro s _
      have hle := card_subsets_le_tri 4 4 s
      have h11 : (((Finset.range (4 + 1) ×ˢ Finset.range (4 + 1)).filter fun p => p.1 ≤ p.2).image
          fun p : ℕ × ℕ => if p.1 = p.2 then (0, 0) else p).card = 11 := by decide
      exact hle.trans_eq h11
    · have hid : (subsets (id : Fin 4 → Fin 4)).card = 11 := by decide
      rw [← hid, best]
      exact Finset.le_sup (f := fun s => (subsets s).card) (by simp)
