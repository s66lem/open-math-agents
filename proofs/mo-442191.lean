import OMAStatements.S_mo_442191
open OMA.S_mo_442191

theorem OMA.solution : type_of% @OMA.S_mo_442191.main := by
  intro X _ _
  classical
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (Filter.cofinite : Filter X)
  letI : TopologicalSpace Prop := ⊥
  letI : DiscreteTopology Prop := ⟨rfl⟩
  let χ : Set X → Prop := fun A => A ∈ U
  let t := TopologicalSpace.induced χ (inferInstance : TopologicalSpace Prop)
  letI : TopologicalSpace (Set X) := t
  have hχ : Continuous χ := continuous_induced_dom
  refine ⟨t, ?_, ?_⟩
  · intro ht
    have hopen : IsOpen (χ ⁻¹' ({True} : Set Prop)) :=
      hχ.isOpen_preimage _ (isOpen_discrete _)
    change @IsOpen (Set X) t (χ ⁻¹' ({True} : Set Prop)) at hopen
    have hopen' : @IsOpen (Set X) ⊤ (χ ⁻¹' ({True} : Set Prop)) := ht ▸ hopen
    have hmem : (Set.univ : Set X) ∈ χ ⁻¹' ({True} : Set Prop) := by
      change χ Set.univ = True
      exact propext (iff_true_intro (Filter.univ_mem : Set.univ ∈ (U : Filter X)))
    have hnmem : (∅ : Set X) ∉ χ ⁻¹' ({True} : Set Prop) := by
      change χ ∅ ≠ True
      intro h
      have hm : (∅ : Set X) ∈ (U : Filter X) := by
        change χ ∅
        exact h.symm ▸ True.intro
      exact Filter.empty_notMem (U : Filter X) hm
    rcases (TopologicalSpace.isOpen_top_iff _).mp hopen' with he | hu
    · simpa [he] using hmem
    · apply hnmem
      rw [hu]
      trivial
  · change Continuous (fun x : X => ({x} : Set X)) ∧
      Continuous (fun ab : Set X × Set X => ab.1 ∪ ab.2) ∧
      Continuous (fun ab : Set X × Set X => ab.1 ∩ ab.2) ∧
      Continuous (fun ab : Set X × Set X => ab.1 \ ab.2)
    have hs (x : X) : χ {x} = False := by
      apply propext
      have hc : ({x} : Set X)ᶜ ∈ (Filter.cofinite : Filter X) := by simp
      exact iff_false_intro ((Ultrafilter.compl_mem_iff_notMem.mp (hU hc)))
    have hp : Continuous (fun ab : Set X × Set X => (χ ab.1, χ ab.2)) :=
      (hχ.comp continuous_fst).prodMk (hχ.comp continuous_snd)
    refine ⟨continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_,
      continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
    · simpa only [Function.comp_def, hs] using (continuous_const : Continuous fun _ : X => False)
    · simpa only [Function.comp_def, χ, Ultrafilter.union_mem_iff] using
        (continuous_of_discreteTopology : Continuous fun p : Prop × Prop => p.1 ∨ p.2).comp hp
    · have heq : χ ∘ (fun ab : Set X × Set X => ab.1 ∩ ab.2) =
          fun ab : Set X × Set X => χ ab.1 ∧ χ ab.2 := by
        funext ab
        apply propext
        change ab.1 ∩ ab.2 ∈ (U : Filter X) ↔ ab.1 ∈ (U : Filter X) ∧ ab.2 ∈ (U : Filter X)
        exact Filter.inter_mem_iff
      rw [heq]
      exact (continuous_of_discreteTopology :
        Continuous fun p : Prop × Prop => p.1 ∧ p.2).comp hp
    · simpa only [Function.comp_def, χ, Ultrafilter.sdiff_mem_iff] using
        (continuous_of_discreteTopology : Continuous fun p : Prop × Prop => p.1 ∧ ¬ p.2).comp hp
