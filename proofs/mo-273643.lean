import OMAStatements.S_mo_273643

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  let bad : Finset (Fin N) := rows.biUnion fun i => Finset.univ.filter fun j => A i j = true
  refine ⟨Finset.univ \ bad, ?_, ?_⟩
  · have hbad : bad.card ≤ rows.card * d := by
      calc bad.card ≤ ∑ i ∈ rows, (Finset.univ.filter fun j : Fin N => A i j = true).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ rows, d := Finset.sum_le_sum fun i _ => hA i
        _ = rows.card * d := by simp
    have hdiff : (Finset.univ \ bad).card = (Finset.univ : Finset (Fin N)).card - bad.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ bad)
    rw [hdiff, Finset.card_univ, Fintype.card_fin]
    omega
  · intro i hi j hj
    rw [Finset.mem_sdiff] at hj
    have hnot : j ∉ bad := hj.2
    have hne : A i j ≠ true := by
      intro ht
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩⟩
    cases h : A i j
    · rfl
    · exact absurd h hne
