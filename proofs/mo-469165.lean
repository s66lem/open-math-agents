import OMAStatements.S_mo_469165

open OMA.S_mo_469165

private def witnessInt : Fin 4 → Fin 4 → ℤ :=
  ![![3, 1, -1, -3],
    ![-3, 3, 1, -1],
    ![-1, -3, 3, 1],
    ![1, -1, -3, 3]]

private lemma witnessInt_rect_bound :
    ∀ S T : Finset (Fin 4), |∑ i ∈ S, ∑ j ∈ T, witnessInt i j| ≤ 4 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_469165.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hadm T
    have hsplit : ∑ p ∈ T, f p.1 p.2 =
        ∑ i : Fin n, rectangle f {i} (Finset.univ.filter fun j => (i, j) ∈ T) := by
      have h1 : ∑ p ∈ T, f p.1 p.2 =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), if p ∈ T then f p.1 p.2 else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext p
        simp
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rectangle, Finset.sum_singleton, Finset.sum_filter]
    rw [hsplit]
    calc ∑ i : Fin n, rectangle f {i} (Finset.univ.filter fun j => (i, j) ∈ T)
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (abs_le.mp (hadm.2 _ _)).2
      _ = (n : ℝ) := by simp
  · let f : Fin 4 → Fin 4 → ℝ := fun i j => (witnessInt i j : ℝ) / 4
    let T : Finset (Fin 4 × Fin 4) :=
      {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 0)}
    refine ⟨f, T, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hsum0 : ∑ i : Fin 4, ∑ j : Fin 4, witnessInt i j = 0 := by decide
        unfold rectangle
        simp only [f, ← Finset.sum_div]
        have hcast : (∑ i : Fin 4, ∑ j : Fin 4, (witnessInt i j : ℝ)) = 0 := by
          exact_mod_cast hsum0
        rw [hcast, zero_div]
      · intro S T'
        unfold rectangle
        simp only [f, ← Finset.sum_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        rw [div_le_one (by norm_num : (0 : ℝ) < 4)]
        have hb := witnessInt_rect_bound S T'
        exact_mod_cast hb
    · have hsumT : ∑ p ∈ T, witnessInt p.1 p.2 = 16 := by decide
      simp only [f, ← Finset.sum_div]
      have hcast : (∑ p ∈ T, (witnessInt p.1 p.2 : ℝ)) = 16 := by exact_mod_cast hsumT
      rw [hcast]
      norm_num
  · intro f hadm
    have h1 := (abs_le.mp (hadm.2 {0, 1} {0, 1})).2
    have h2 := (abs_le.mp (hadm.2 {1, 2} {1, 2})).2
    have h3 := (abs_le.mp (hadm.2 {2, 3} {2, 3})).2
    have h4 := (abs_le.mp (hadm.2 {0, 3} {0, 3})).2
    have h5 := (abs_le.mp (hadm.2 {0, 2} {1, 3})).1
    have h6 := (abs_le.mp (hadm.2 {1, 3} {0, 2})).1
    simp only [rectangle, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true] at h1 h2 h3 h4 h5 h6
    rw [Fin.sum_univ_four]
    linarith
