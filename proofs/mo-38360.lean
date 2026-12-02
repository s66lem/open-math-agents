import OMAStatements.S_mo_38360

open OMA.S_mo_38360 Matrix

private lemma tensorMul (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tensorPower d A * tensorPower d B = tensorPower d (A * B) := by
  classical
  ext x z
  simp only [Matrix.mul_apply, tensorPower, ← Finset.prod_mul_distrib]
  simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 2))
    (fun i : Fin d => fun j : Fin 2 => A (x i) j * B j (z i)))

private lemma tensorOne (d : ℕ) :
    tensorPower d (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [tensorPower, Matrix.one_apply]
  · have hi : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hi
    rw [Matrix.one_apply_ne hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem OMA.solution : type_of% @OMA.S_mo_38360.main := by
  classical
  intro d n k y
  have h₁ : inverse k * base k = 1 := by
    fin_cases k <;> decide +kernel
  have h₂ : base k * inverse k = 1 := by
    fin_cases k <;> decide +kernel
  let z := tensorPower d (inverse k) *ᵥ y
  have hinv (v : Word d → ℕ) :
      tensorPower d (base k) *ᵥ rationalCounts v = y ↔ rationalCounts v = z := by
    constructor
    · intro hv
      dsimp [z]
      rw [← hv, Matrix.mulVec_mulVec, tensorMul, h₁, tensorOne, Matrix.one_mulVec]
    · intro hv
      rw [hv]
      dsimp [z]
      rw [Matrix.mulVec_mulVec, tensorMul, h₂, tensorOne, Matrix.one_mulVec]
  unfold transformedMass originalMass
  change (∑ v ∈ histograms d n, _) = dite (∃ v ∈ histograms d n, rationalCounts v = z) _ _
  by_cases h : ∃ v ∈ histograms d n, rationalCounts v = z
  · rw [dif_pos h]
    have hv := h.choose_spec
    rw [Finset.sum_eq_single h.choose]
    · rw [if_pos ((hinv _).mpr hv.2)]
    · intro v _ hne
      apply if_neg
      intro he
      apply hne
      funext i
      have hval := congrFun (((hinv v).mp he).trans hv.2.symm) i
      change (v i : ℚ) = (h.choose i : ℚ) at hval
      exact_mod_cast hval
    · exact fun hn => (hn hv.1).elim
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro v hv
    exact if_neg (fun he => h ⟨v, hv, (hinv v).mp he⟩)
