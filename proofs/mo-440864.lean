import OMAStatements.S_mo_440864

open OMA.S_mo_440864

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440864.main) := by
  intro h
  let u : (Fin 1 → ℝ) → ℝ := fun x => Real.exp (x 0)
  have hlim : (1 : ℝ) ≤ Real.sqrt (1 - (-3)) / 2 := by norm_num
  have hdiff : ContDiff ℝ 2 u := by dsimp [u]; fun_prop
  have hg (x : Fin 1 → ℝ) : u x ≤ (1 : ℝ) * Real.exp (1 * ∑ i, |x i|) := by
    simpa [u, Fin.sum_univ_one] using Real.exp_le_exp.mpr (le_abs_self (x 0))
  have hlap (x : Fin 1 → ℝ) : laplacian u x = u x := by
    have hf : (fun t : ℝ => u (x + Pi.single 0 t)) =
        (fun t : ℝ => Real.exp (x 0) * Real.exp t) := by
      funext t
      simp [u, Real.exp_add]
    rw [laplacian, Fin.sum_univ_one, hf]
    simp [ deriv_const_mul_field, deriv_const_mul_field', Real.deriv_exp, u]
  have hsub (x : Fin 1 → ℝ) : -laplacian u x + u x ≤ 0 := by rw [hlap]; linarith
  exact (Real.exp_pos ((0 : Fin 1 → ℝ) 0)).not_ge
    (h 1 (by decide) (-3) 1 1 (by norm_num) (by norm_num) hlim (by norm_num) u hdiff hg hsub 0)
