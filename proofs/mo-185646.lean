import OMAStatements.S_mo_185646

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  constructor
  · rintro ⟨hne, heval⟩
    have hex : ∃ i : Fin d, s i ≠ t i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    classical
    refine ⟨Pi.single i₀ (s i₀ - t i₀)⁻¹, heval, ?_⟩
    rw [Finset.sum_eq_single i₀]
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hi₀)]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  · rintro ⟨u, heval, hsum⟩
    refine ⟨?_, heval⟩
    intro heq
    subst heq
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
