import OMAStatements.S_mo_171803

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  constructor
  · intro c d hne x ⟨hc, hd⟩
    have hcoord_lt : ∀ (i : Fin 3) (b : Bool) (u : Fin 3 → ℝ),
        OMA.S_mo_171803.cone i b u → ∀ j : Fin 3, |u j| < 1 := by
      intro i b u hu j
      rcases hu with ⟨hpos, hlt1, hsum⟩
      have hsq : (OMA.S_mo_171803.height i b u) ^ 2 = (u i) ^ 2 := by
        unfold OMA.S_mo_171803.height; cases b <;> simp
      by_cases hj : j = i
      · subst hj
        rw [abs_lt]
        unfold OMA.S_mo_171803.height at hpos hlt1
        cases b <;> simp at hpos hlt1 <;> constructor <;> linarith
      · have hle : (u j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (u k) ^ 2 :=
          Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun k _ => sq_nonneg _)
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hlt : (u j) ^ 2 < 1 := by nlinarith
        rw [abs_lt]
        constructor <;> nlinarith
    have hcell : c.1 = d.1 := by
      funext j
      have h1 := hcoord_lt c.2.1 c.2.2 _ hc j
      have h2 := hcoord_lt d.2.1 d.2.2 _ hd j
      have habs : |2 * ((c.1 j : ℝ) - (d.1 j : ℝ))| < 2 := by
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have hdiff : |(c.1 j : ℝ) - (d.1 j : ℝ)| < 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
        linarith
      have hint : |c.1 j - d.1 j| < 1 := by exact_mod_cast hdiff
      rw [abs_lt] at hint
      omega
    set u : Fin 3 → ℝ := fun j => x j - 2 * (c.1 j : ℝ)
    have hcu : OMA.S_mo_171803.cone c.2.1 c.2.2 u := hc
    have hdu : OMA.S_mo_171803.cone d.2.1 d.2.2 u := by
      unfold OMA.S_mo_171803.translated at hd
      rw [← hcell] at hd
      exact hd
    by_cases hi : c.2.1 = d.2.1
    · have hb : c.2.2 ≠ d.2.2 := by
        intro hbe
        apply hne
        exact Prod.ext hcell (Prod.ext hi hbe)
      have h1 := hcu.1
      have h2 := hdu.1
      rw [← hi] at h2
      unfold OMA.S_mo_171803.height at h1 h2
      cases hc2 : c.2.2 <;> cases hd2 : d.2.2 <;> simp_all <;> linarith
    · have h1 : (u d.2.1) ^ 2 < (u c.2.1) ^ 2 := by
        have hle : (u d.2.1) ^ 2 ≤ ∑ k ∈ Finset.univ.erase c.2.1, (u k) ^ 2 :=
          Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun k _ => sq_nonneg _)
            (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)
        have hsq : (OMA.S_mo_171803.height c.2.1 c.2.2 u) ^ 2 = (u c.2.1) ^ 2 := by
          unfold OMA.S_mo_171803.height; cases c.2.2 <;> simp
        linarith [hcu.2.2]
      have h2 : (u c.2.1) ^ 2 < (u d.2.1) ^ 2 := by
        have hle : (u c.2.1) ^ 2 ≤ ∑ k ∈ Finset.univ.erase d.2.1, (u k) ^ 2 :=
          Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun k _ => sq_nonneg _)
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
        have hsq : (OMA.S_mo_171803.height d.2.1 d.2.2 u) ^ 2 = (u d.2.1) ^ 2 := by
          unfold OMA.S_mo_171803.height; cases d.2.2 <;> simp
        linarith [hdu.2.2]
      linarith
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
