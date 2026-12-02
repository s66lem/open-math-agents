import OMAStatements.S_mo_467094

open OMA.S_mo_467094

theorem OMA.solution : type_of% @OMA.S_mo_467094.main := by
  intro G _ _ _
  have hset (g : G) : Group.conjugatesOfSet ({g} : Set G) = {x | IsConj g x} := by
    ext x
    simp [Group.mem_conjugatesOfSet_iff]
  constructor
  · intro h g hg
    rw [← hset g, ← Subgroup.normalClosure]
    rcases h.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure {g}) inferInstance with hb | ht
    · have hm : g ∈ Subgroup.normalClosure ({g} : Set G) :=
        Subgroup.subset_normalClosure (by simp)
      rw [hb, Subgroup.mem_bot] at hm
      exact (hg hm).elim
    · exact ht
  · intro h
    refine { eq_bot_or_eq_top_of_normal := ?_ }
    intro H hH
    letI : H.Normal := hH
    by_cases hb : H = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨g, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
      have hg : (g : G) ≠ 1 := fun he => hne (Subtype.ext he)
      apply top_unique
      rw [← h g hg, ← hset g, ← Subgroup.normalClosure]
      exact Subgroup.normalClosure_le_normal (by simpa using g.property)
