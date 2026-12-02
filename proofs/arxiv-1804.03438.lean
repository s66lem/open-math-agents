import OMAStatements.S_arxiv_1804_03438

open OMA.S_arxiv_1804_03438
open scoped InnerProductSpace

private lemma adjoint_frame_bounds {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : (H →L[ℂ] H)ˣ) (f : H) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hF : HasOrbitFrameBounds T f A B) (n : ℤ) (x : H) :
    Real.sqrt (A / B) * ‖x‖ ≤ ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ∧
    ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ≤ Real.sqrt (B / A) * ‖x‖ := by
  have hsum_eq : ∑' j : ℤ, ‖⟪(↑(T ^ n) : H →L[ℂ] H).adjoint x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 =
      ∑' j : ℤ, ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 := by
    have hpt : ∀ j : ℤ,
        ‖⟪(↑(T ^ n) : H →L[ℂ] H).adjoint x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 =
        ‖⟪x, (↑(T ^ (n + j)) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 := by
      intro j
      rw [ContinuousLinearMap.adjoint_inner_left]
      congr 3
      rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, ← zpow_add]
    simp_rw [hpt]
    exact Equiv.tsum_eq (Equiv.addLeft n) (fun j => ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2)
  have hFx := hF x
  have hFadj := hF ((↑(T ^ n) : H →L[ℂ] H).adjoint x)
  dsimp only at hFx hFadj
  rw [hsum_eq] at hFadj
  have hlow_sq : (Real.sqrt (A / B) * ‖x‖) ^ 2 ≤ ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hA.le hB.le)]
    have h1 : A * ‖x‖ ^ 2 ≤ B * ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ^ 2 := hFx.2.1.trans hFadj.2.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    linarith
  have hhigh_sq : ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ^ 2 ≤ (Real.sqrt (B / A) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hB.le hA.le)]
    have h1 : A * ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := hFadj.2.1.trans hFx.2.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    linarith
  exact ⟨le_of_sq_le_sq hlow_sq (norm_nonneg _),
    le_of_sq_le_sq hhigh_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03438.main := by
  intro H _ _ _ T f A B hA hB hF n x
  refine ⟨?_, (adjoint_frame_bounds T f A B hA hB hF n x).1⟩
  have hnorm_adj : ‖(↑(T ^ (-n)) : H →L[ℂ] H).adjoint‖ ≤ Real.sqrt (B / A) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro y
    exact (adjoint_frame_bounds T f A B hA hB hF (-n) y).2
  have hnorm_inv : ‖(↑(T ^ (-n)) : H →L[ℂ] H)‖ ≤ Real.sqrt (B / A) := by
    rwa [← ContinuousLinearMap.adjoint.norm_map]
  have hx_eq : x = (↑(T ^ (-n)) : H →L[ℂ] H) ((↑(T ^ n) : H →L[ℂ] H) x) := by
    rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, ContinuousLinearMap.one_apply]
  have hle : ‖x‖ ≤ Real.sqrt (B / A) * ‖(↑(T ^ n) : H →L[ℂ] H) x‖ := by
    calc ‖x‖ = ‖(↑(T ^ (-n)) : H →L[ℂ] H) ((↑(T ^ n) : H →L[ℂ] H) x)‖ := by rw [← hx_eq]
      _ ≤ ‖(↑(T ^ (-n)) : H →L[ℂ] H)‖ * ‖(↑(T ^ n) : H →L[ℂ] H) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.sqrt (B / A) * ‖(↑(T ^ n) : H →L[ℂ] H) x‖ :=
          mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)
  have hprod : Real.sqrt (A / B) * Real.sqrt (B / A) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hA.le hB.le)]
    have : A / B * (B / A) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  calc Real.sqrt (A / B) * ‖x‖
      ≤ Real.sqrt (A / B) * (Real.sqrt (B / A) * ‖(↑(T ^ n) : H →L[ℂ] H) x‖) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = (Real.sqrt (A / B) * Real.sqrt (B / A)) * ‖(↑(T ^ n) : H →L[ℂ] H) x‖ := by ring
    _ = ‖(↑(T ^ n) : H →L[ℂ] H) x‖ := by rw [hprod, one_mul]
