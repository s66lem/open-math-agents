import OMAStatements.S_mo_31920

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have hd0 : ∀ s, deriv (fun u => OMA.S_mo_31920.latitude r h u 0) s = -(r * Real.sin s) := by
    intro s
    simpa [OMA.S_mo_31920.latitude] using ((Real.hasDerivAt_cos s).const_mul r).deriv
  have hd1 : ∀ s, deriv (fun u => OMA.S_mo_31920.latitude r h u 1) s = r * Real.cos s := by
    intro s
    simpa [OMA.S_mo_31920.latitude] using ((Real.hasDerivAt_sin s).const_mul r).deriv
  have hd2 : ∀ s, deriv (fun u => OMA.S_mo_31920.latitude r h u 2) s = 0 := by
    intro s
    simpa [OMA.S_mo_31920.latitude] using deriv_const s h
  have hdd0 : deriv (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 0) s) t =
      -(r * Real.cos t) := by
    have hfun : (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 0) s) =
        (fun s => -(r * Real.sin s)) := funext hd0
    rw [hfun]
    exact (((Real.hasDerivAt_sin t).const_mul r).neg).deriv
  have hdd1 : deriv (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 1) s) t =
      -(r * Real.sin t) := by
    have hfun : (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 1) s) =
        (fun s => r * Real.cos s) := funext hd1
    rw [hfun]
    simpa using ((Real.hasDerivAt_cos t).const_mul r).deriv
  have hdd2 : deriv (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 2) s) t = 0 := by
    have hfun : (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 2) s) =
        (fun _ => (0 : ℝ)) := funext hd2
    rw [hfun]
    exact deriv_const t (0 : ℝ)
  have hsc := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_31920.sqNorm OMA.S_mo_31920.latitude
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  · ext i
    fin_cases i <;> simp [OMA.S_mo_31920.latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · unfold OMA.S_mo_31920.sqNorm
    dsimp only
    rw [hd0 t, hd1 t, hd2 t]
    nlinarith
  · unfold OMA.S_mo_31920.sqNorm OMA.S_mo_31920.tangentAcceleration
    rw [hdd0, hdd1, hdd2]
    simp only [OMA.S_mo_31920.latitude, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnum : (-(r * Real.cos t) + r ^ 2 * (r * Real.cos t)) ^ 2 +
        (-(r * Real.sin t) + r ^ 2 * (r * Real.sin t)) ^ 2 + (0 + r ^ 2 * h) ^ 2 =
        r ^ 2 * h ^ 2 := by
      linear_combination (r ^ 2 * (r ^ 2 - 1) ^ 2) * hsc + (r ^ 2 * (r ^ 2 - 1)) * hh
    rw [hnum]
    field_simp [hr.ne']
