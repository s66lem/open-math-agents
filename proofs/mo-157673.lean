import OMAStatements.S_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  have hdeg : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X 0
  obtain ⟨c, C, X₀, hc, _, hX⟩ := h 1 (MvPolynomial.X 0) 1 (by omega) (by rw [hdeg]; omega) (by norm_num)
  let X : ℝ := max X₀ (6 / c)
  have hlow := (hX X (le_max_left _ _)).1
  rw [hdeg] at hlow
  simp only [Nat.cast_one, div_one, Real.rpow_one] at hlow
  have hsub :
      {x : Fin 1 → ℤ | -(X) ≤ (MvPolynomial.eval x (MvPolynomial.X 0) : ℤ) ∧
        (MvPolynomial.eval x (MvPolynomial.X 0) : ℤ) ≤ X ∧
        (∃ i : Fin 1, (1 : ℝ) < |(x i : ℝ)|) ∧
        (∀ i : Fin 1, |(x i : ℝ)| ≤ 2 * (1 : ℝ))} ⊆
      (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-2 : ℤ) 2) : Set (Fin 1 → ℤ)) := by
    intro x hx
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi := hx.2.2.2 i
    rw [mul_one, abs_le] at hi
    constructor
    · exact_mod_cast hi.1
    · exact_mod_cast hi.2
  have hcard : OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1)) X 1 ≤ 5 := by
    unfold OMA.S_mo_157673.count
    calc
      {x : Fin 1 → ℤ | -(X) ≤ (MvPolynomial.eval x (MvPolynomial.X 0) : ℤ) ∧
          (MvPolynomial.eval x (MvPolynomial.X 0) : ℤ) ≤ X ∧
          (∃ i : Fin 1, (1 : ℝ) < |(x i : ℝ)|) ∧
          (∀ i : Fin 1, |(x i : ℝ)| ≤ 2 * (1 : ℝ))}.ncard
        ≤ (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-2 : ℤ) 2) : Set (Fin 1 → ℤ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-2 : ℤ) 2)).card :=
          Set.ncard_coe_finset _
      _ = 5 := by decide
  have hcardR : (OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1)) X 1 : ℝ) ≤ 5 := by exact_mod_cast hcard
  have h6 : 6 ≤ c * X := by
    have hX6 : 6 / c ≤ X := le_max_right _ _
    have hcne : c ≠ 0 := ne_of_gt hc
    calc
      (6 : ℝ) = c * (6 / c) := by field_simp
      _ ≤ c * X := mul_le_mul_of_nonneg_left hX6 (le_of_lt hc)
  linarith
