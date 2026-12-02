import OMAStatements.S_mo_361215

open OMA.S_mo_361215 Finset

private noncomputable def steinerStep (a b : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact if A.card = a ∧ ¬ ∃ Y ∈ F, A ⊆ Y then
    let M := (F.biUnion id ∪ A).sup id + 1
    insert (A ∪ Finset.Ico M (M + (b - a))) F
  else
    F

private noncomputable def steinerChain (a b : ℕ) (enum : ℕ → Finset ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | n + 1 => steinerStep a b (steinerChain a b enum n) (enum n)

theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b _ hab
  classical
  obtain ⟨encode, hinj⟩ := Countable.exists_injective_nat (Finset ℕ)
  let enum : ℕ → Finset ℕ := Function.invFun encode
  have henum : Function.Surjective enum :=
    fun A => ⟨encode A, Function.leftInverse_invFun hinj A⟩
  let ch : ℕ → Finset (Finset ℕ) := steinerChain a b enum
  have hsub_succ : ∀ n, ch n ⊆ ch (n + 1) := by
    intro n
    dsimp only [ch, steinerChain, steinerStep]
    split_ifs
    · exact subset_insert _ _
    · exact Subset.rfl
  have hmono : ∀ m n, m ≤ n → ch m ⊆ ch n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (hsub_succ k)
  have hinv : ∀ n, (∀ Y ∈ ch n, Y.card = b) ∧
      (∀ Y₁ ∈ ch n, ∀ Y₂ ∈ ch n, Y₁ ≠ Y₂ → (Y₁ ∩ Y₂).card < a) := by
    intro n
    induction n with
    | zero =>
      simp [ch, steinerChain]
    | succ n ih =>
      rcases ih with ⟨hcard, hinter⟩
      dsimp only [ch, steinerChain, steinerStep]
      split_ifs with hcond
      · rcases hcond with ⟨hAcard, hno⟩
        let M : ℕ := ((ch n).biUnion id ∪ enum n).sup id + 1
        let tail : Finset ℕ := Finset.Ico M (M + (b - a))
        let Ynew : Finset ℕ := enum n ∪ tail
        have hdisj_A : Disjoint (enum n) tail := by
          rw [Finset.disjoint_left]
          intro x hxA hxT
          have hle : x ≤ ((ch n).biUnion id ∪ enum n).sup id :=
            Finset.le_sup (f := id) (mem_union_right _ hxA)
          have hge : M ≤ x := (Finset.mem_Ico.mp hxT).1
          omega
        have hYnew_card : Ynew.card = b := by
          rw [card_union_of_disjoint hdisj_A, hAcard, Nat.card_Ico]
          omega
        have hdisj_old : ∀ Y ∈ ch n, Disjoint Y tail := by
          intro Y hY
          rw [Finset.disjoint_left]
          intro x hxY hxT
          have hxU : x ∈ (ch n).biUnion id ∪ enum n :=
            mem_union_left _ (mem_biUnion.mpr ⟨Y, hY, hxY⟩)
          have hle : x ≤ ((ch n).biUnion id ∪ enum n).sup id :=
            Finset.le_sup (f := id) hxU
          have hge : M ≤ x := (Finset.mem_Ico.mp hxT).1
          omega
        have hinter_new : ∀ Y ∈ ch n, (Ynew ∩ Y).card < a := by
          intro Y hY
          have heq : Ynew ∩ Y = enum n ∩ Y := by
            ext x
            simp only [Ynew, mem_inter, mem_union]
            constructor
            · rintro ⟨hxA | hxT, hxY⟩
              · exact ⟨hxA, hxY⟩
              · exact absurd hxT (Finset.disjoint_left.mp (hdisj_old Y hY) hxY)
            · rintro ⟨hxA, hxY⟩
              exact ⟨Or.inl hxA, hxY⟩
          rw [heq]
          have hss : enum n ∩ Y ⊂ enum n := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
            intro hEq
            apply hno
            refine ⟨Y, hY, ?_⟩
            rw [← hEq]
            exact inter_subset_right
          have hlt := card_lt_card hss
          omega
        refine ⟨?_, ?_⟩
        · intro Y hY
          rcases mem_insert.mp hY with rfl | hY'
          · exact hYnew_card
          · exact hcard Y hY'
        · intro Y₁ hY₁ Y₂ hY₂ hne
          rcases mem_insert.mp hY₁ with rfl | hY₁' <;>
            rcases mem_insert.mp hY₂ with rfl | hY₂'
          · exact absurd rfl hne
          · exact hinter_new Y₂ hY₂'
          · rw [inter_comm]; exact hinter_new Y₁ hY₁'
          · exact hinter Y₁ hY₁' Y₂ hY₂' hne
      · exact ⟨hcard, hinter⟩
  let B : Set (Finset ℕ) := ⋃ n : ℕ, (ch n : Set (Finset ℕ))
  refine ⟨B, ?_, ?_⟩
  · intro Y hY
    rcases Set.mem_iUnion.mp hY with ⟨n, hn⟩
    exact (hinv n).1 Y hn
  · intro A hA
    obtain ⟨k, hk⟩ := henum A
    have hex : ∃ Y ∈ ch (k + 1), A ⊆ Y := by
      dsimp only [ch, steinerChain, steinerStep]
      rw [hk]
      split_ifs with hcond
      · exact ⟨A ∪ Finset.Ico _ _, mem_insert_self _ _, subset_union_left⟩
      · push Not at hcond
        exact hcond hA
    rcases hex with ⟨Y, hY, hAY⟩
    refine ⟨Y, ⟨Set.mem_iUnion.mpr ⟨k + 1, hY⟩, hAY⟩, ?_⟩
    rintro Y' ⟨hY'B, hAY'⟩
    rcases Set.mem_iUnion.mp hY'B with ⟨m, hm⟩
    let N := max (k + 1) m
    have hY_N : Y ∈ ch N := hmono (k + 1) N (le_max_left _ _) hY
    have hY'_N : Y' ∈ ch N := hmono m N (le_max_right _ _) hm
    by_contra hne
    have hlt := (hinv N).2 Y' hY'_N Y hY_N hne
    have hsub : A ⊆ Y' ∩ Y := subset_inter hAY' hAY
    have hle : A.card ≤ (Y' ∩ Y).card := card_le_card hsub
    omega
