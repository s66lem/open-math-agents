import OMAStatements.S_mo_231938

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro hcomm
    have hdiag : ∀ i j : Fin n, i ≠ j → A i j = 0 := by
      intro i j hij
      let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k => if k = i then -1 else 1
      have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext r s
        simp only [U, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_apply, Pi.star_apply, mul_ite, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_eq_single r]
        · by_cases hrs : r = s
          · subst hrs; by_cases hri : r = i <;> simp [hri]
          · simp [hrs]
        · intro k _ hkr; simp [hkr.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hAU := congr_fun (congr_fun (hcomm U hU) i) j
      simp only [U, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, hij.symm,
        mul_one, neg_mul, one_mul] at hAU
      have h2 : (2 : ℂ) * A i j = 0 := by
        calc (2 : ℂ) * A i j = A i j - (-A i j) := by ring
          _ = 0 := by rw [← hAU, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hsame : ∀ i j : Fin n, A i i = A j j := by
      intro i j
      let σ : Equiv.Perm (Fin n) := Equiv.swap i j
      let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r s => if σ r = s then 1 else 0
      have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext r s
        simp only [U, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        rw [Finset.sum_eq_single (σ r)]
        · by_cases hrs : r = s
          · subst hrs; simp
          · have hne : σ s ≠ σ r := fun h => hrs (σ.injective h.symm)
            simp [hrs, hne]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hAU := congr_fun (congr_fun (hcomm U hU) i) j
      simp only [U, Matrix.mul_apply, Matrix.of_apply] at hAU
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at hAU
      · have hσ : σ i = j := Equiv.swap_apply_left i j
        simp only [hσ, ↓reduceIte, mul_one, one_mul] at hAU
        exact hAU
      · intro k _ hk; rw [hdiag k j hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; rw [hdiag i k hk.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by ext i; exact Fin.elim0 i⟩
    · refine ⟨A ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply, hsame i ⟨0, Nat.pos_of_ne_zero hn⟩]
      · simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij, hdiag i j hij]
  · rintro ⟨c, rfl⟩ U _
    ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
