import OMAStatements.S_mo_79322
import Mathlib

open OMA.S_mo_79322 in
theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have hn' : n ≠ 0 := Nat.ne_of_gt hn
  have hmem (d : ℕ) : d ∈ pairedDivisors n ↔ d ∣ n := by
    simp only [pairedDivisors, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨_, hd⟩ | ⟨e, ⟨_, he⟩, rfl⟩)
      · exact hd
      · exact Nat.div_dvd_of_dvd he
    · intro hd
      have hd0 := Nat.pos_of_dvd_of_pos hd hn
      have hprod := Nat.div_mul_cancel hd
      rcases Nat.le_sqrt_of_eq_mul hprod.symm with he | he
      · have he' : n / d ∣ n := Nat.div_dvd_of_dvd hd
        right
        refine ⟨n / d, ⟨⟨Nat.pos_of_dvd_of_pos he' hn, he⟩, he'⟩, ?_⟩
        calc
          n / (n / d) = ((n / d) * d) / (n / d) := by rw [hprod]
          _ = d := Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos he' hn)
      · exact Or.inl ⟨⟨hd0, he⟩, hd⟩
  refine ⟨hmem, ?_, ?_⟩
  · intro h
    have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
    refine ⟨⟨(hmem _).mp hm.1, hm.2⟩, ?_⟩
    intro b hb
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨(hmem _).mpr hb.1, hb.2⟩)
  · intro h
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    refine ⟨⟨(hmem _).mp hm.1, hm.2⟩, ?_⟩
    intro b hb
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨(hmem _).mpr hb.1, hb.2⟩)
