import OMAStatements.S_mo_369051

open OMA.S_mo_369051

theorem OMA.solution : type_of% @OMA.S_mo_369051.main := by
  intro n k E hE
  classical
  constructor
  · intro i
    let T := (Finset.univ.erase i).powersetCard (k - 1)
    have h : (E.filter (fun e => i ∈ e)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun e => e.erase i)
      · intro e he
        obtain ⟨he, hi⟩ := Finset.mem_filter.mp he
        exact Finset.mem_powersetCard.mpr ⟨by
          intro j hj
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem hi, hE e he]⟩
      · intro a ha b hb hab
        exact Finset.erase_injOn' i (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    simpa [T, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i)] using h
  · refine ⟨E.card, ?_⟩
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := E) (fun i e => i ∈ e)
    change (∑ i : Fin n, (E.filter (fun e => i ∈ e)).card) =
      ∑ e ∈ E, (Finset.univ.filter (fun i => i ∈ e)).card at h
    rw [h]
    simp only [Finset.filter_univ_mem]
    calc
      (∑ e ∈ E, e.card) = ∑ _e ∈ E, k := Finset.sum_congr rfl hE
      _ = k * E.card := by simp [Nat.mul_comm]
