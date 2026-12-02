import OMAStatements.S_mo_365064

open OMA.S_mo_365064

theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  classical
  intro X Y _ _ adj w wY _ hn hz hr hc hwY
  let nbr (x : X) := Finset.univ.filter (adj x)
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp (by
    intro s
    let t := s.biUnion nbr
    have hrow (x : X) (hx : x ∈ s) : ∑ y ∈ t, w x y = 1 := by
      rw [← hr x]
      apply Finset.sum_subset (Finset.subset_univ t)
      intro y _ hy
      exact hz x y fun h => hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have hle : (s.card : ℝ) ≤ (t.card : ℝ) := by
      calc
        _ = ∑ x ∈ s, (1 : ℝ) := by simp
        _ = ∑ x ∈ s, ∑ y ∈ t, w x y := (Finset.sum_congr rfl hrow).symm
        _ = ∑ y ∈ t, ∑ x ∈ s, w x y := Finset.sum_comm
        _ ≤ ∑ y ∈ t, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro y hy
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (fun x _ _ => hn x y)).trans ((hc y).symm ▸ hwY)
        _ = _ := by simp
    exact_mod_cast hle)
  exact ⟨f, hf, fun x => (Finset.mem_filter.mp (hmem x)).2⟩
