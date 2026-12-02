import OMAStatements.S_mo_134127

theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      have h0 : x 1 = c * x 0 := by
        simpa [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congr_fun hc 0
      have h1 : x 2 = c * x 1 := by
        simpa [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congr_fun hc 1
      have h2 : (0 : ℂ) = c * x 2 := by
        simpa [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congr_fun hc 2
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨by simpa using h0, by simpa using h1⟩
      · have hx2 : x 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hc0
        have hx1 : x 1 = 0 := (mul_eq_zero.mp (hx2 ▸ h1).symm).resolve_left hc0
        exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨0, ?_⟩
      ext i
      fin_cases i <;>
        simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx1, hx2]
  · intro T hTJ hTJH
    have e00 : T 0 0 = T 1 1 := by
      have := congr_fun (congr_fun hTJ 0) 1
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] using this
    have e11 : T 1 1 = T 2 2 := by
      have := congr_fun (congr_fun hTJ 1) 2
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] using this
    have e10 : T 1 0 = 0 := by
      have := congr_fun (congr_fun hTJ 0) 0
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] using this.symm
    have e20 : T 2 0 = 0 := by
      have := congr_fun (congr_fun hTJ 1) 0
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] using this.symm
    have e21 : T 2 1 = 0 := by
      have := congr_fun (congr_fun hTJ 2) 2
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] using this
    have e01 : T 0 1 = 0 := by
      have := congr_fun (congr_fun hTJH 0) 0
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using this
    have e02 : T 0 2 = 0 := by
      have := congr_fun (congr_fun hTJH 0) 1
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using this
    have e12 : T 1 2 = 0 := by
      have := congr_fun (congr_fun hTJH 2) 2
      simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using this.symm
    refine ⟨T 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, Matrix.one_apply, e00, e11, e10, e20, e21, e01, e02, e12]
  · let W : Submodule ℂ OMA.S_mo_134127.V :=
      { carrier := {x | x 2 = 0}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢
          simp [Pi.add_apply, ha, hb]
        zero_mem' := rfl
        smul_mem' := fun c {x} hx => by
          simp only [Set.mem_setOf_eq] at hx ⊢
          simp [Pi.smul_apply, hx] }
    refine ⟨W, ⟨fun x hx => hx.2, fun h => ?_⟩, ⟨Set.subset_univ _, fun h => ?_⟩, fun x hx => ?_⟩
    · have hmem : (![0, 1, 0] : OMA.S_mo_134127.V) ∈ (W : Set OMA.S_mo_134127.V) := rfl
      have hax := h hmem
      exact one_ne_zero hax.1
    · have hmem : (![0, 0, 1] : OMA.S_mo_134127.V) ∈ (W : Set OMA.S_mo_134127.V) :=
        h (Set.mem_univ _)
      exact one_ne_zero hmem
    · change (OMA.S_mo_134127.J.mulVec x) 2 = 0
      simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
