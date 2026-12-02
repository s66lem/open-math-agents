import OMAStatements.S_mo_124111

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hp hd
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hn
  have hc : p.coeff n = 1 := hd ▸ hp.coeff_natDegree
  by_contra h
  have hlt (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      |p.eval x| < (1 / 2 : ℝ) ^ (n - 1) :=
    lt_of_not_ge (fun hx' => h ⟨x, hx, hx'⟩)
  have h_pos := abs_lt.mp (hlt 1 (by norm_num [Set.mem_Icc]))
  have h_neg := abs_lt.mp (hlt (-1) (by norm_num [Set.mem_Icc]))
  rcases hn' with rfl | rfl | rfl
  · have e (x : ℝ) : p.eval x = p.coeff 0 + x := by
      rw [Polynomial.eval_eq_sum_range, hd]
      simp [Finset.sum_range_succ, hc]
    rw [e] at h_pos h_neg
    norm_num at h_pos h_neg
    linarith [h_pos.2, h_neg.1]
  · have e (x : ℝ) : p.eval x = p.coeff 0 + p.coeff 1 * x + x ^ 2 := by
      rw [Polynomial.eval_eq_sum_range, hd]
      simp [Finset.sum_range_succ, hc]
    have h_zero := abs_lt.mp (hlt 0 (by norm_num [Set.mem_Icc]))
    rw [e] at h_pos h_neg h_zero
    norm_num at h_pos h_neg h_zero
    linarith [h_pos.2, h_neg.2, h_zero.1]
  · have e (x : ℝ) : p.eval x =
        p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + x ^ 3 := by
      rw [Polynomial.eval_eq_sum_range, hd]
      simp [Finset.sum_range_succ, hc]
    have hhalf := abs_lt.mp (hlt (1 / 2) (by norm_num [Set.mem_Icc]))
    have hnhalf := abs_lt.mp (hlt (-(1 / 2)) (by norm_num [Set.mem_Icc]))
    rw [e] at h_pos h_neg hhalf hnhalf
    norm_num at h_pos h_neg hhalf hnhalf
    linarith [h_pos.2, h_neg.1, hhalf.1, hnhalf.2]
