import OMAStatements.S_mo_44528

theorem OMA.solution : type_of% @OMA.S_mo_44528.main := by
  intro H hH _ h
  let p : ℝ := 2 * H
  have hp : 1 < p := by
    dsimp [p]
    linarith
  let e : ℝ := (1 / 4 : ℝ) ^ (p - 1)⁻¹
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hel : e < 1 := by
    calc
      e < (1 / 4 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
          (inv_pos.mpr (sub_pos.mpr hp))
      _ = 1 := Real.rpow_zero _
  have hep : e ^ p = e * (1 / 4) := by
    rw [show p = 1 + (p - 1) by ring, Real.rpow_add he, Real.rpow_one]
    have hpow : e ^ (p - 1) = (1 / 4 : ℝ) := by
      dsimp [e]
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (sub_ne_zero.mpr hp.ne'), Real.rpow_one]
    rw [hpow]
  let t : Fin 2 → ℝ := ![1, 1 - e]
  let c : Fin 2 → ℝ := ![1, -1]
  have hh := h 2 t c (by
    intro i
    fin_cases i
    · norm_num [t]
    · exact sub_nonneg.mpr hel.le)
  change 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
    c i * c j * ((max (t i) (t j) ^ p - |t j - t i| ^ p) / 2) at hh
  have habs : |1 - e - 1| = e := by
    rw [show 1 - e - 1 = -e by ring, abs_neg, abs_of_pos he]
  have habs' : |1 - (1 - e)| = e := by
    rw [show 1 - (1 - e) = e by ring, abs_of_pos he]
  have he1 : 1 - e ≤ 1 := by linarith
  have hzero : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  simp only [Fin.sum_univ_two, t, c, Matrix.cons_val_zero, Matrix.cons_val_one,
    max_self, max_eq_left he1, max_eq_right he1, habs, habs', sub_self,
    abs_zero, hzero, Real.one_rpow, hep] at hh
  have hb : (1 - e) ^ p ≤ 1 - e :=
    Real.rpow_le_self_of_le_one (by linarith) he1 hp.le
  linarith
