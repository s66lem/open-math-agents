import OMAStatements.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V precedence duration deadline v lo hi hlo hhi hbound delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    have hb := hbound s hs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd0, hd1⟩
    by_cases heq : hi v = lo v
    · refine ⟨lo, hlo, by linarith⟩
    · have hpos : 0 < hi v - lo v := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq).symm
      let t : ℝ := delay / (hi v - lo v)
      have ht0 : 0 ≤ t := div_nonneg hd0 (le_of_lt hpos)
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr hd1
      refine ⟨fun u => (1 - t) * lo u + t * hi u, ?_, ?_⟩
      · refine ⟨fun u => ⟨?_, ?_⟩, fun u w huw => ?_⟩
        · nlinarith [(hlo.1 u).1, (hhi.1 u).1]
        · nlinarith [(hlo.1 u).2, (hhi.1 u).2]
        · nlinarith [hlo.2 u w huw, hhi.2 u w huw]
      · dsimp only [t]
        have hne : hi v - lo v ≠ 0 := ne_of_gt hpos
        field_simp
        ring
