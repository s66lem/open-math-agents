import OMAStatements.S_mo_134762

theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n _ u v huv _
  have hparam : ∀ s : ℝ,
      let x := (s ^ 2 - 1) / (s ^ 2 + 1)
      let y := 2 * s / (s ^ 2 + 1)
      x ^ 2 + y ^ 2 = 1 ∧ (x ≠ 1 ∨ y ≠ 0) ∧
      (OMA.S_mo_134762.productAt u v x y < OMA.S_mo_134762.productAt u v 1 0 ↔
        OMA.S_mo_134762.polynomialTest u v s) := by
    intro s
    have hpos : 0 < s ^ 2 + 1 := by positivity
    have hne : s ^ 2 + 1 ≠ 0 := hpos.ne'
    refine ⟨by field_simp; ring, Or.inl ?_, ?_⟩
    · intro h1
      rw [div_eq_one_iff_eq hne] at h1
      linarith
    · unfold OMA.S_mo_134762.polynomialTest
      conv_lhs =>
        lhs
        unfold OMA.S_mo_134762.productAt
      have hterm : ∀ i : Fin n,
          1 - (u i * ((s ^ 2 - 1) / (s ^ 2 + 1)) + v i * (2 * s / (s ^ 2 + 1))) =
            ((1 - u i) * s ^ 2 - 2 * v i * s + (1 + u i)) / (s ^ 2 + 1) := by
        intro i
        field_simp
        ring
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [div_lt_iff₀ (pow_pos hpos n), mul_comm (OMA.S_mo_134762.productAt u v 1 0)]
  constructor
  · intro h s
    have hp := hparam s
    exact hp.2.2.mp (h _ _ hp.1 hp.2.1)
  · intro h x y hxy hne1
    have hx1 : x ≠ 1 := by
      intro hx
      rcases hne1 with h1 | h2
      · exact h1 hx
      · apply h2
        nlinarith [sq_nonneg y]
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    let s : ℝ := y / (1 - x)
    have hp := hparam s
    have hx_eq : (s ^ 2 - 1) / (s ^ 2 + 1) = x := by
      have hdenom : s ^ 2 + 1 = 2 / (1 - x) := by
        dsimp [s]; field_simp; nlinarith
      have hnum : s ^ 2 - 1 = 2 * x / (1 - x) := by
        dsimp [s]; field_simp; nlinarith
      rw [hnum, hdenom]
      field_simp
    have hy_eq : 2 * s / (s ^ 2 + 1) = y := by
      have hdenom : s ^ 2 + 1 = 2 / (1 - x) := by
        dsimp [s]; field_simp; nlinarith
      rw [hdenom]
      dsimp [s]
      field_simp
    rw [← hx_eq, ← hy_eq]
    exact hp.2.2.mpr (h s)
