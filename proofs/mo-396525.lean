import OMAStatements.S_mo_396525

open Matrix


theorem OMA.solution : type_of% @OMA.S_mo_396525.main := by
  classical
  intro d
  cases d with
  | zero =>
    intro M _ _ _
    refine ⟨1, fun _ => 1, fun _ => Equiv.refl _, by norm_num, by simp, by simp, ?_⟩
    apply Matrix.ext
    intro i
    exact Fin.elim0 i
  | succ n =>
    intro M hM hR hC
    let S : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
      {σ.permMatrix ℝ | σ : Equiv.Perm (Fin (n + 1))}
    have hMS : M ∈ convexHull ℝ S := by
      change M ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm (Fin (n + 1))}
      rw [← doublyStochastic_eq_convexHull_permMatrix]
      exact mem_doublyStochastic_iff_sum.mpr ⟨hM, hR, hC⟩
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := fun A i j => A i.castSucc j.castSucc
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hPS : P M ∈ convexHull ℝ (P '' S) := by
      rw [← P.image_convexHull]
      exact ⟨M, hMS, rfl⟩
    obtain ⟨ι, hι, z, w, hz, ha, hw, hws, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hPS
    letI : Fintype ι := hι
    have hz' (i : ι) : ∃ σ : Equiv.Perm (Fin (n + 1)), P (σ.permMatrix ℝ) = z i := by
      obtain ⟨B, ⟨τ, hτ⟩, h⟩ := hz (Set.mem_range_self i)
      exact ⟨τ, hτ ▸ h⟩
    choose σ hσ using hz'
    let N := ∑ i, w i • (σ i).permMatrix ℝ
    have hPN : P N = P M := by
      simp only [N, map_sum, map_smul, hσ, hsum]
    have hrow (i : Fin (n+1)) : ∑ j, N i j = 1 := by
      simp only [N, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic
        (permMatrix_mem_doublyStochastic (R := ℝ)), mul_one]
      exact hws
    have hcol (j : Fin (n+1)) : ∑ i, N i j = 1 := by
      simp only [N, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic
        (permMatrix_mem_doublyStochastic (R := ℝ)), mul_one]
      exact hws
    have hblock (i j : Fin n) : N i.castSucc j.castSucc = M i.castSucc j.castSucc :=
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hPN
    have hright (i : Fin n) : N i.castSucc (Fin.last n) = M i.castSucc (Fin.last n) := by
      have h₁ := hrow i.castSucc
      have h₂ := hR i.castSucc
      rw [Fin.sum_univ_castSucc] at h₁ h₂
      simp only [hblock] at h₁
      linarith
    have hbottom (j : Fin n) : N (Fin.last n) j.castSucc = M (Fin.last n) j.castSucc := by
      have h₁ := hcol j.castSucc
      have h₂ := hC j.castSucc
      rw [Fin.sum_univ_castSucc] at h₁ h₂
      simp only [hblock] at h₁
      linarith
    have hcorner : N (Fin.last n) (Fin.last n) = M (Fin.last n) (Fin.last n) := by
      have h₁ := hrow (Fin.last n)
      have h₂ := hR (Fin.last n)
      rw [Fin.sum_univ_castSucc] at h₁ h₂
      simp only [hbottom] at h₁
      linarith
    have hNM : N = M := by
      apply Matrix.ext
      intro i j
      exact Fin.lastCases (Fin.lastCases hcorner hbottom j)
        (fun i => Fin.lastCases (hright i) (hblock i) j) i
    have hcard : Fintype.card ι ≤ n*n+1 := by
      refine ha.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
      simpa only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] using
        (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
    let e := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, w ∘ e, σ ∘ e, ?_, fun i => (hw (e i)).le, ?_, ?_⟩
    · have hc : (Fintype.card ι : ℤ) ≤ (n : ℤ) * n + 1 := by exact_mod_cast hcard
      simpa only [Nat.cast_succ, add_sub_cancel_right, pow_two] using hc
    · exact (Equiv.sum_comp e w).trans hws
    · exact (Equiv.sum_comp e (fun i => w i • (σ i).permMatrix ℝ)).trans hNM
