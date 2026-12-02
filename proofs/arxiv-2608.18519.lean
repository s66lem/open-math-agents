import OMAStatements.S_arxiv_2608_18519

open OMA.S_arxiv_2608_18519

private lemma outsideAtoms_mem {L : Type} [Fintype L] [Lattice L] [OrderBot L]
    {x a : L} : a ∈ outsideAtoms x ↔ IsAtom a ∧ ¬ a ≤ x := by
  classical
  simp [outsideAtoms]

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18519.main := by
  classical
  intro L _ _ _ rank beta hb hr ha
  constructor
  · funext x
    have hs : (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
        (beta x / beta (x ⊔ a)) * radial rank beta 0 (x ⊔ a)) = 0 := by
      apply Finset.sum_eq_zero
      intro a hmem
      obtain ⟨hat, hle⟩ := outsideAtoms_mem.mp hmem
      simp [radial, hr x a hat hle]
    simp [radialDerivative, hs]
  · intro k hk
    funext x
    by_cases hx : rank x = k
    · have hxt : x ≠ ⊤ := by
        intro e
        rw [e] at hx
        omega
      obtain ⟨a, hat, hale⟩ := ha x hxt
      have hp : (outsideAtoms x).Nonempty := ⟨a, outsideAtoms_mem.mpr ⟨hat, hale⟩⟩
      have hcard : ((outsideAtoms x).card : ℝ) ≠ 0 := by
        exact_mod_cast hp.card_pos.ne'
      have hs : (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
          (beta x / beta (x ⊔ a)) * radial rank beta (k + 1) (x ⊔ a)) =
          ∑ _a ∈ outsideAtoms x, ((k + 1 : ℕ) : ℝ) * beta x := by
        apply Finset.sum_congr rfl
        intro a hmem
        obtain ⟨hama, hale'⟩ := outsideAtoms_mem.mp hmem
        rw [radial, hr x a hama hale', hx, if_pos rfl]
        rw [mul_assoc, div_mul_cancel₀ _ (hb _)]
      rw [radialDerivative, hs]
      simp only [Finset.sum_const, nsmul_eq_mul, radial, hx, if_true]
      exact (mul_div_cancel_left₀ _ hcard)
    · have hs : (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
          (beta x / beta (x ⊔ a)) * radial rank beta (k + 1) (x ⊔ a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a hmem
        obtain ⟨hat, hale⟩ := outsideAtoms_mem.mp hmem
        have hne : rank (x ⊔ a) ≠ k + 1 := by rw [hr x a hat hale]; omega
        simp [radial, hne]
      rw [radialDerivative, hs]
      simp [radial, hx]
