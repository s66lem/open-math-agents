import OMAStatements.S_mo_263670

open Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  set M : ℝ := univ.sup' univ_nonempty u
  set m : ℝ := univ.inf' univ_nonempty u
  have hsplit : ∀ (c h : ℝ), h ≠ 0 →
      h * Real.log (∑ j : Fin (n + 1), Real.exp (u j / h)) =
        c + h * Real.log (∑ j : Fin (n + 1), Real.exp ((u j - c) / h)) := by
    intro c h hh
    have hsum_eq : ∑ j : Fin (n + 1), Real.exp (u j / h) =
        Real.exp (c / h) * ∑ j : Fin (n + 1), Real.exp ((u j - c) / h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hpos : 0 < ∑ j : Fin (n + 1), Real.exp ((u j - c) / h) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    rw [hsum_eq, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hpos), Real.log_exp, mul_add]
    congr 1
    field_simp
  have h1 : ∀ h : ℝ, 0 < h → h * Real.log (∑ j, Real.exp (u j / h)) =
      M + h * Real.log (∑ j, Real.exp ((u j - M) / h)) :=
    fun h hh => hsplit M h (ne_of_gt hh)
  have h2 : ∀ h : ℝ, h < 0 → h * Real.log (∑ j, Real.exp (u j / h)) =
      m + h * Real.log (∑ j, Real.exp ((u j - m) / h)) :=
    fun h hh => hsplit m h (ne_of_lt hh)
  refine ⟨h1, h2, ?_, ?_⟩
  · have hbound : ∀ h : ℝ, 0 < h →
        M ≤ h * Real.log (∑ j, Real.exp (u j / h)) ∧
        h * Real.log (∑ j, Real.exp (u j / h)) ≤ M + h * Real.log (n + 1 : ℝ) := by
      intro h hh
      rw [h1 h hh]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty u
      change M = u j₀ at hj₀
      have hge1 : (1 : ℝ) ≤ ∑ j : Fin (n + 1), Real.exp ((u j - M) / h) := by
        calc (1 : ℝ) = Real.exp ((u j₀ - M) / h) := by rw [hj₀, sub_self, zero_div, Real.exp_zero]
          _ ≤ ∑ j : Fin (n + 1), Real.exp ((u j - M) / h) :=
            Finset.single_le_sum (f := fun j : Fin (n + 1) => Real.exp ((u j - M) / h))
              (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j₀)
      have hleN : ∑ j : Fin (n + 1), Real.exp ((u j - M) / h) ≤ (n + 1 : ℝ) := by
        calc ∑ j : Fin (n + 1), Real.exp ((u j - M) / h)
            ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Finset.le_sup' u (Finset.mem_univ j)))
                (le_of_lt hh)
          _ = (n + 1 : ℝ) := by simp
      have hlog0 : 0 ≤ Real.log (∑ j : Fin (n + 1), Real.exp ((u j - M) / h)) :=
        Real.log_nonneg hge1
      have hlogN : Real.log (∑ j : Fin (n + 1), Real.exp ((u j - M) / h)) ≤ Real.log (n + 1 : ℝ) :=
        Real.log_le_log (by linarith) hleN
      exact ⟨by nlinarith, by nlinarith⟩
    have ht_lo : Tendsto (fun _ : ℝ => M) (𝓝[>] 0) (𝓝 M) := tendsto_const_nhds
    have ht_hi : Tendsto (fun h : ℝ => M + h * Real.log (n + 1 : ℝ)) (𝓝[>] 0) (𝓝 M) := by
      have hcont : Continuous (fun h : ℝ => M + h * Real.log (n + 1 : ℝ)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hbound h hh).1
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hbound h hh).2
  · have hbound : ∀ h : ℝ, h < 0 →
        m + h * Real.log (n + 1 : ℝ) ≤ h * Real.log (∑ j, Real.exp (u j / h)) ∧
        h * Real.log (∑ j, Real.exp (u j / h)) ≤ m := by
      intro h hh
      rw [h2 h hh]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty u
      change m = u j₀ at hj₀
      have hge1 : (1 : ℝ) ≤ ∑ j : Fin (n + 1), Real.exp ((u j - m) / h) := by
        calc (1 : ℝ) = Real.exp ((u j₀ - m) / h) := by rw [hj₀, sub_self, zero_div, Real.exp_zero]
          _ ≤ ∑ j : Fin (n + 1), Real.exp ((u j - m) / h) :=
            Finset.single_le_sum (f := fun j : Fin (n + 1) => Real.exp ((u j - m) / h))
              (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j₀)
      have hleN : ∑ j : Fin (n + 1), Real.exp ((u j - m) / h) ≤ (n + 1 : ℝ) := by
        calc ∑ j : Fin (n + 1), Real.exp ((u j - m) / h)
            ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Real.exp_le_one_iff]
              exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Finset.inf'_le u (Finset.mem_univ j)))
                (le_of_lt hh)
          _ = (n + 1 : ℝ) := by simp
      have hlog0 : 0 ≤ Real.log (∑ j : Fin (n + 1), Real.exp ((u j - m) / h)) :=
        Real.log_nonneg hge1
      have hlogN : Real.log (∑ j : Fin (n + 1), Real.exp ((u j - m) / h)) ≤ Real.log (n + 1 : ℝ) :=
        Real.log_le_log (by linarith) hleN
      exact ⟨by nlinarith, by nlinarith⟩
    have ht_lo : Tendsto (fun h : ℝ => m + h * Real.log (n + 1 : ℝ)) (𝓝[<] 0) (𝓝 m) := by
      have hcont : Continuous (fun h : ℝ => m + h * Real.log (n + 1 : ℝ)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht_hi : Tendsto (fun _ : ℝ => m) (𝓝[<] 0) (𝓝 m) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hbound h hh).1
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hbound h hh).2
