import OMAStatements.S_mo_436687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  let c : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 0) ℚ) := fun _ _ => 1
  obtain ⟨r, hr, a, b, hab, _⟩ := h ℚ 1 0 (by omega) c (by
    intro i j
    exact Fin.elim0 j)
  have hzero : r = 0 := by omega
  subst r
  have h00 := congrFun (congrFun hab 0) 0
  simpa [Matrix.mul_apply, c] using h00
