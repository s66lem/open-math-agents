import OMAStatements.S_mo_168721

theorem OMA.solution : type_of% @OMA.S_mo_168721.main := by
  intro k n hkn A
  let ι : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w j => if h : j.val < k + 1 then w ⟨j.val, h⟩ else 0
      map_add' := fun w1 w2 => by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c w => by ext j; dsimp; split_ifs <;> simp }
  let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := (Matrix.mulVecLin A).comp ι
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨w1, w2, hLw, hne⟩ := hnot_inj
  let w : Fin (k + 1) → ℝ := w1 - w2
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hLw0 : L w = 0 := by
    dsimp [w]
    rw [map_sub, hLw, sub_self]
  refine ⟨ι w, ?_, hLw0, ?_⟩
  · intro hv0
    apply hw_ne
    ext i
    have hi := congr_fun hv0 ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, i.isLt, ↓reduceDIte, Pi.zero_apply] at hi
    exact hi
  · intro j hj
    have hnot : ¬ j.val < k + 1 := by omega
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte]
