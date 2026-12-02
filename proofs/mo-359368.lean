import OMAStatements.S_mo_359368

open OMA.S_mo_359368

theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  have hneg : (-1 : ℤ) ∈ (⊥ : SaturatedSubmonoid ℤ) :=
    SaturatedSubmonoid.mem_bot_iff.mpr isUnit_one.neg
  have hmem : (-2 : ℤ) ∈ differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid := by
    exact Ideal.subset_span ⟨-1, hneg, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    refine ⟨?_, Submonoid.gc_saturation R⟩
    intro S I
    rw [differences, Ideal.span_le]
    constructor
    · intro h x hx
      exact h ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      exact h hx
  · intro h
    have hz := (h ⊥ ⊥).2 bot_le hmem
    simpa using hz
  · intro h
    let I : Ideal ℤ := Ideal.span {2}
    have hI : I ≤ differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using
        (differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid).neg_mem hmem))
    have h3 : (3 : ℤ) ∈ (onePlus I).saturation := by
      refine Submonoid.mem_saturation_iff.mpr ⟨1, ?_⟩
      change (3 : ℤ) * 1 - 1 ∈ I
      norm_num [I, Ideal.mem_span_singleton]
    exact (by norm_num [Int.isUnit_iff] : ¬ IsUnit (3 : ℤ)) (SaturatedSubmonoid.mem_bot_iff.mp ((h I ⊥).2 hI h3))
