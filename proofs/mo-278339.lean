import OMAStatements.S_mo_278339

theorem OMA.solution : type_of% @OMA.S_mo_278339.main := by
  intro r l k t hr hrk hkl ht htr
  constructor
  · intro D U V hreg hmax hUcard
    rcases hmax with ⟨hUsub, _, hVne, hVeq, _⟩
    have hbi : (U.biUnion D).card ≤ t * (l - k) := by
      calc (U.biUnion D).card
          ≤ ∑ i ∈ U, (D i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ U, (l - k) := Finset.sum_congr rfl (fun i hi => (hreg i (hUsub hi)).2)
        _ = t * (l - k) := by rw [Finset.sum_const, hUcard, smul_eq_mul]
    have hV1 : 1 ≤ V.card := Finset.one_le_card.mpr hVne
    have hV2 : l - t * (l - k) ≤ V.card := by
      have hsdiff := Finset.le_card_sdiff (U.biUnion D) (Finset.range l)
      rw [Finset.card_range, ← hVeq] at hsdiff
      omega
    have hmax_le : max 1 (l - t * (l - k)) ≤ V.card := max_le hV1 hV2
    unfold OMA.S_mo_278339.bound
    rw [hUcard]
    exact Nat.mul_le_mul_left t hmax_le
  · by_cases hlt : t * (l - k) < l
    · let D : ℕ → Finset ℕ := fun i =>
        if i < t then Finset.Ico (i * (l - k)) ((i + 1) * (l - k)) else Finset.Ico k l
      let U : Finset ℕ := Finset.range t
      let V : Finset ℕ := Finset.Ico (t * (l - k)) l
      refine ⟨D, U, V, ?_, ?_, by simp [U], ?_⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        by_cases hit : i < t
        · simp only [D, if_pos hit]
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_Ico] at hx
            rw [Finset.mem_range]
            have hle : (i + 1) * (l - k) ≤ t * (l - k) := Nat.mul_le_mul_right (l - k) (by omega)
            omega
          · rw [Nat.card_Ico]
            have : (i + 1) * (l - k) = i * (l - k) + (l - k) := by ring
            omega
        · simp only [D, if_neg hit]
          refine ⟨?_, by rw [Nat.card_Ico]⟩
          intro x hx
          rw [Finset.mem_Ico] at hx
          rw [Finset.mem_range]
          omega
      · have hbi : U.biUnion D = Finset.range (t * (l - k)) := by
          ext x
          simp only [Finset.mem_biUnion, U, Finset.mem_range]
          constructor
          · rintro ⟨i, hi, hx⟩
            simp only [D, if_pos hi, Finset.mem_Ico] at hx
            have hle : (i + 1) * (l - k) ≤ t * (l - k) := Nat.mul_le_mul_right (l - k) (by omega)
            omega
          · intro hx
            refine ⟨x / (l - k), ?_, ?_⟩
            · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
            · have hi : x / (l - k) < t := (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
              simp only [D, if_pos hi, Finset.mem_Ico]
              have hdiv := Nat.div_add_mod x (l - k)
              have hmod := Nat.mod_lt x (by omega : 0 < l - k)
              have hmul : (x / (l - k) + 1) * (l - k) = (l - k) * (x / (l - k)) + (l - k) := by ring
              have hmul2 : x / (l - k) * (l - k) = (l - k) * (x / (l - k)) := mul_comm _ _
              omega
        refine ⟨fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) htr),
          ⟨0, Finset.mem_range.mpr ht⟩, ⟨l - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
        · rw [hbi]
          ext x
          simp only [V, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
          omega
        · intro i hi hdisj
          by_contra hni
          have hit : ¬ i < t := fun h => hni (Finset.mem_range.mpr h)
          have hmemD : l - 1 ∈ D i := by
            simp only [D, if_neg hit, Finset.mem_Ico]; omega
          have hmemV : l - 1 ∈ V := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact Finset.disjoint_left.mp hdisj hmemD hmemV
      · unfold OMA.S_mo_278339.bound
        simp only [U, V, Finset.card_range, Nat.card_Ico]
        rw [max_eq_right (by omega)]
    · let D : ℕ → Finset ℕ := fun i =>
        if i < t then (Finset.Ico (i * (l - k)) ((i + 1) * (l - k))).image (· % (l - 1))
        else Finset.Ico k l
      let U : Finset ℕ := Finset.range t
      let V : Finset ℕ := {l - 1}
      refine ⟨D, U, V, ?_, ?_, by simp [U], ?_⟩
      · intro i hi
        by_cases hit : i < t
        · simp only [D, if_pos hit]
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rw [Finset.mem_range]
            have := Nat.mod_lt a (by omega : 0 < l - 1)
            omega
          · rw [Finset.card_image_of_injOn]
            · rw [Nat.card_Ico]
              have : (i + 1) * (l - k) = i * (l - k) + (l - k) := by ring
              omega
            · intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
              have hmul : (i + 1) * (l - k) = i * (l - k) + (l - k) := by ring
              have hda := Nat.div_add_mod a (l - 1)
              have hdb := Nat.div_add_mod b (l - 1)
              have hlt1 : l - k < l - 1 := by omega
              have hdiff : a / (l - 1) = b / (l - 1) := by nlinarith
              change a % (l - 1) = b % (l - 1) at hab
              rw [hdiff] at hda
              omega
        · simp only [D, if_neg hit]
          refine ⟨?_, by rw [Nat.card_Ico]⟩
          intro x hx
          rw [Finset.mem_Ico] at hx
          rw [Finset.mem_range]
          omega
      · have hbi : U.biUnion D = Finset.range (l - 1) := by
          ext x
          simp only [Finset.mem_biUnion, U, Finset.mem_range]
          constructor
          · rintro ⟨i, hi, hx⟩
            simp only [D, if_pos hi, Finset.mem_image] at hx
            rcases hx with ⟨a, _, rfl⟩
            exact Nat.mod_lt a (by omega)
          · intro hx
            have hxl : x < t * (l - k) := by omega
            have hi : x / (l - k) < t := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxl
            refine ⟨x / (l - k), hi, ?_⟩
            simp only [D, if_pos hi, Finset.mem_image, Finset.mem_Ico]
            refine ⟨x, ?_, Nat.mod_eq_of_lt hx⟩
            have hdiv := Nat.div_add_mod x (l - k)
            have hmod := Nat.mod_lt x (by omega : 0 < l - k)
            have hmul : (x / (l - k) + 1) * (l - k) = (l - k) * (x / (l - k)) + (l - k) := by ring
            have hmul2 : x / (l - k) * (l - k) = (l - k) * (x / (l - k)) := mul_comm _ _
            omega
        refine ⟨fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) htr),
          ⟨0, Finset.mem_range.mpr ht⟩, Finset.singleton_nonempty _, ?_, ?_⟩
        · rw [hbi]
          ext x
          simp only [V, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_range]
          omega
        · intro i hi hdisj
          by_contra hni
          have hit : ¬ i < t := fun h => hni (Finset.mem_range.mpr h)
          have hmemD : l - 1 ∈ D i := by
            simp only [D, if_neg hit, Finset.mem_Ico]; omega
          have hmemV : l - 1 ∈ V := Finset.mem_singleton_self _
          exact Finset.disjoint_left.mp hdisj hmemD hmemV
      · unfold OMA.S_mo_278339.bound
        simp only [U, V, Finset.card_range, Finset.card_singleton]
        rw [show l - t * (l - k) = 0 by omega, max_eq_left (by omega)]
