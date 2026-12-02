import OMAStatements.S_mo_90824
open OMA.S_mo_90824

theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  let S : Set ℝ := {r | ∃ p : Fin 4 → ℝ × ℝ, IsConvexQuad p ∧ r = maxTri p / area4 p}
  change sInf S = 1 / 2
  have hw : (1 / 2 : ℝ) ∈ S := by
    refine ⟨![(0, 0), (1, 0), (1, 1), (0, 1)], ?_, ?_⟩
    · norm_num [IsConvexQuad, cross, Matrix.cons_val_two, Matrix.cons_val_three]
    · norm_num [maxTri, triArea, area4, cross, max_def, Matrix.cons_val_two, Matrix.cons_val_three]
  have hbound : ∀ r ∈ S, (1 / 2 : ℝ) ≤ r := by
    rintro r ⟨p, hp, rfl⟩
    have h₁ := hp.1
    have h₂ : 0 < cross (p 0) (p 2) (p 3) := by
      have h := hp.2.2.1
      have he : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by
        unfold cross
        ring
      rwa [he]
    have harea : 2 * area4 p = cross (p 0) (p 1) (p 2) + cross (p 0) (p 2) (p 3) := by
      unfold area4 cross
      ring
    have hpos : 0 < area4 p := by linarith
    have hle₁ : triArea (p 0) (p 1) (p 2) ≤ maxTri p :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hle₂ : triArea (p 0) (p 2) (p 3) ≤ maxTri p :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    simp only [triArea, abs_of_pos h₁] at hle₁
    simp only [triArea, abs_of_pos h₂] at hle₂
    apply (le_div_iff₀ hpos).2
    linarith
  exact le_antisymm (csInf_le ⟨1 / 2, hbound⟩ hw) (le_csInf ⟨1 / 2, hw⟩ hbound)
