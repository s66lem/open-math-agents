import OMAStatements.S_wp_square_packing_in_a_square

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hbox, hsep⟩
    by_contra hlt
    push Not at hlt
    let f : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨⌊(p i).1⌋₊, Nat.floor_lt (hbox i).1 |>.mpr (by change (p i).1 < (3 : ℝ); linarith [(hbox i).2.1])⟩,
       ⟨⌊(p i).2⌋₊, Nat.floor_lt (hbox i).2.2.1 |>.mpr (by change (p i).2 < (3 : ℝ); linarith [(hbox i).2.2.2])⟩)
    have hcard : Fintype.card (Fin 3 × Fin 3) < Fintype.card (Fin 12) := by norm_num
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, hfeq⟩
    have h1 : ⌊(p i).1⌋₊ = ⌊(p j).1⌋₊ := congr_arg (fun q => q.1.val) hfeq
    have h2 : ⌊(p i).2⌋₊ = ⌊(p j).2⌋₊ := congr_arg (fun q => q.2.val) hfeq
    have hlt1 : |(p i).1 - (p j).1| < 1 := by
      have hi1 := Nat.floor_le (hbox i).1
      have hi2 := Nat.lt_floor_add_one (p i).1
      have hj1 := Nat.floor_le (hbox j).1
      have hj2 := Nat.lt_floor_add_one (p j).1
      rw [h1] at hi1 hi2
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hlt2 : |(p i).2 - (p j).2| < 1 := by
      have hi1 := Nat.floor_le (hbox i).2.2.1
      have hi2 := Nat.lt_floor_add_one (p i).2
      have hj1 := Nat.floor_le (hbox j).2.2.1
      have hj2 := Nat.lt_floor_add_one (p j).2
      rw [h2] at hi1 hi2
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => (((i.val % 4 : ℕ) : ℝ), ((i.val / 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have h1 : i.val % 4 ≤ 3 := by omega
      have h2 : i.val / 4 ≤ 2 := by omega
      have h1r : ((i.val % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h1
      have h2r : ((i.val / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
      exact ⟨by positivity, by linarith, by positivity, by linarith⟩
    · intro i j hij
      have hne : i.val % 4 ≠ j.val % 4 ∨ i.val / 4 ≠ j.val / 4 := by
        by_contra h
        push Not at h
        apply hij
        exact Fin.ext (by omega)
      rcases hne with hm | hd
      · left
        change (1 : ℝ) ≤ |((i.val % 4 : ℕ) : ℝ) - ((j.val % 4 : ℕ) : ℝ)|
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have hc : ((i.val % 4 : ℕ) : ℝ) + 1 ≤ ((j.val % 4 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hc : ((j.val % 4 : ℕ) : ℝ) + 1 ≤ ((i.val % 4 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      · right
        change (1 : ℝ) ≤ |((i.val / 4 : ℕ) : ℝ) - ((j.val / 4 : ℕ) : ℝ)|
        rcases lt_or_gt_of_ne hd with hlt | hgt
        · have hc : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ ((j.val / 4 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hc : ((j.val / 4 : ℕ) : ℝ) + 1 ≤ ((i.val / 4 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
