import OMAStatements.S_mo_102644

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; simp [OMA.S_mo_102644.reflectZero]
  · intro x; simp [OMA.S_mo_102644.reflectOne]
  · intro x; simp [OMA.S_mo_102644.reflectOne, OMA.S_mo_102644.reflectZero]; ring
  · intro x
    let k : ℤ := ⌊x / 2⌋
    have hk1 : (k : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
    have hk2 : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
    have hex : ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ OMA.S_mo_102644.orbit x y := by
      by_cases h : x - 2 * (k : ℝ) ≤ 1
      · refine ⟨x - 2 * (k : ℝ), ⟨by linarith, h⟩, k, Or.inl (by ring)⟩
      · refine ⟨2 * (k : ℝ) + 2 - x, ⟨by linarith, by linarith⟩, k + 1, Or.inr ?_⟩
        push_cast; ring
    rcases hex with ⟨y0, hy0, horb0⟩
    refine ⟨y0, ⟨hy0, horb0⟩, ?_⟩
    rintro y ⟨⟨hy_lo, hy_hi⟩, ⟨m, hm⟩⟩
    rcases horb0 with ⟨n, hn⟩
    have hcases : (y - y0 = 2 * ((n - m : ℤ) : ℝ)) ∨ (y + y0 = 2 * ((m - n : ℤ) : ℝ)) ∨
        (y + y0 = 2 * ((n - m : ℤ) : ℝ)) ∨ (y - y0 = 2 * ((m - n : ℤ) : ℝ)) := by
      rcases hn with h1 | h1 <;> rcases hm with h2 | h2
      · left; push_cast; linarith
      · right; left; push_cast; linarith
      · right; right; left; push_cast; linarith
      · right; right; right; push_cast; linarith
    have hint0 : ∀ (a b : ℝ) (d : ℤ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        a - b = 2 * (d : ℝ) → a = b := by
      intro a b d ha0 ha1 hb0 hb1 hd
      have hd0 : d = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith
      subst hd0; simp at hd; linarith
    have hint1 : ∀ (a b : ℝ) (d : ℤ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        a + b = 2 * (d : ℝ) → a = b := by
      intro a b d ha0 ha1 hb0 hb1 hd
      have hd01 : d = 0 ∨ d = 1 := by
        by_contra hne
        push Not at hne
        have hlt_or_gt : d < 0 ∨ 1 < d := by omega
        rcases hlt_or_gt with hlt | hgt
        · have : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith
      rcases hd01 with rfl | rfl <;> simp at hd <;> linarith
    rcases hcases with h | h | h | h
    · exact hint0 y y0 (n - m) hy_lo hy_hi hy0.1 hy0.2 h
    · exact hint1 y y0 (m - n) hy_lo hy_hi hy0.1 hy0.2 h
    · exact hint1 y y0 (n - m) hy_lo hy_hi hy0.1 hy0.2 h
    · exact hint0 y y0 (m - n) hy_lo hy_hi hy0.1 hy0.2 h
