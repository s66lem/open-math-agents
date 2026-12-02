import OMAStatements.S_mo_91331

open OMA.S_mo_91331

private def sizes {X : Type} (xs : List (Finset X)) (s : Finset X) : Set ℕ :=
  {m | ∃ P : Finset (Finset X), P.card = m ∧
    (∀ a ∈ P, a ∈ xs ∧ a ⊆ s) ∧ (P : Set (Finset X)).PairwiseDisjoint id}

private theorem packing_correct {X : Type} [DecidableEq X]
    (xs : List (Finset X)) (hn : xs.Nodup) (s : Finset X) :
    IsGreatest (sizes xs s) (packingRec xs s) := by
  induction xs generalizing s with
  | nil =>
    change IsGreatest (sizes [] s) 0
    constructor
    · exact ⟨∅, rfl, by simp, by simp⟩
    · rintro m ⟨P, hcard, hP, _⟩
      have hzero : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb => List.not_mem_nil (hP b hb).1
      rw [← hcard, hzero]
      exact Nat.le_refl 0
  | cons a xs ih =>
    obtain ⟨hna, hnx⟩ := List.nodup_cons.mp hn
    let u := packingRec xs s
    let v := packingRec xs (s \ a)
    have hu := ih hnx s
    have hv := ih hnx (s \ a)
    have skip : u ∈ sizes (a :: xs) s := by
      obtain ⟨P, hcard, hP, hd⟩ := hu.1
      exact ⟨P, hcard, fun b hb => ⟨List.mem_cons_of_mem a (hP b hb).1, (hP b hb).2⟩, hd⟩
    by_cases ha : a ⊆ s
    · have take : v + 1 ∈ sizes (a :: xs) s := by
        obtain ⟨P, hcard, hP, hd⟩ := hv.1
        have hnot : a ∉ P := fun hap => hna (hP a hap).1
        refine ⟨insert a P, by rw [Finset.card_insert_of_notMem hnot, hcard], ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact ⟨List.mem_cons_self, ha⟩
          · exact ⟨List.mem_cons_of_mem a (hP b hb).1,
              fun x hx => (Finset.mem_sdiff.mp ((hP b hb).2 hx)).1⟩
        · have hdisj (b : Finset X) (hb : b ∈ P) : Disjoint b a :=
            Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp ((hP b hb).2 hx)).2
          intro b hb c hc hbc
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact (hbc rfl).elim
            · exact (hdisj c hc').symm
          · rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact hdisj b hb'
            · exact hd hb' hc' hbc
      unfold packingRec
      rw [if_pos ha]
      change IsGreatest (sizes (a :: xs) s) (max u (v+1))
      constructor
      · rcases le_total u (v + 1) with h | h
        · simpa only [max_eq_right h] using take
        · simpa only [max_eq_left h] using skip
      · rintro m ⟨P, hcard, hP, hd⟩
        by_cases hap : a ∈ P
        · have herase : (P.erase a).card ∈ sizes xs (s \ a) := by
            refine ⟨P.erase a, rfl, ?_, hd.subset (fun _ hb => (Finset.mem_erase.mp hb).2)⟩
            intro b hb
            obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
            refine ⟨(List.mem_cons.mp (hP b hb).1).resolve_left hne, ?_⟩
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨(hP b hb).2 hx, Finset.disjoint_left.mp (hd hb hap hne) hx⟩
          have hbound := hv.2 herase
          have hsize := Finset.card_erase_add_one hap
          have hmv : m ≤ v + 1 := by omega
          exact hmv.trans (le_max_right _ _)
        · have hmem : m ∈ sizes xs s := by
            refine ⟨P, hcard, ?_, hd⟩
            intro b hb
            exact ⟨(List.mem_cons.mp (hP b hb).1).resolve_left
              (fun he => hap (he ▸ hb)), (hP b hb).2⟩
          exact (hu.2 hmem).trans (le_max_left _ _)
    · unfold packingRec
      rw [if_neg ha]
      change IsGreatest (sizes (a :: xs) s) u
      refine ⟨skip, ?_⟩
      rintro m ⟨P, hcard, hP, hd⟩
      apply hu.2
      refine ⟨P, hcard, ?_, hd⟩
      intro b hb
      exact ⟨(List.mem_cons.mp (hP b hb).1).resolve_left
        (fun he => ha (he ▸ (hP b hb).2)), (hP b hb).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_91331.main := by
  intro X _ _ _ k α _ _ exactDiameter _
  let xs := candidates (X := X) k α exactDiameter
  have h := packing_correct xs.toList (Finset.nodup_toList _) (Finset.univ : Finset X)
  simpa [sizes, xs, candidates] using h