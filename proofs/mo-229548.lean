import OMAStatements.S_mo_229548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  classical
  intro n c _ hc
  let L : Finset (Sum (Fin n) (Fin n)) := Finset.univ.image Sum.inl
  let R : Finset (Sum (Fin n) (Fin n)) := Finset.univ.image Sum.inr
  let S : Finset (Finset (Sum (Fin n) (Fin n))) := L.powerset ∪ R.powerset
  refine ⟨S, ?_, ?_⟩
  · intro A hA
    let AL : Finset (Sum (Fin n) (Fin n)) := A.filter fun x => x.isLeft = true
    let AR : Finset (Sum (Fin n) (Fin n)) := A.filter fun x => x.isRight = true
    have hAL_sub : AL ⊆ A := Finset.filter_subset _ _
    have hAR_sub : AR ⊆ A := Finset.filter_subset _ _
    have hAL_mem : AL ∈ S := by
      refine Finset.mem_union_left _ (Finset.mem_powerset.mpr ?_)
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hxl⟩
      cases x with
      | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      | inr j => simp at hxl
    have hAR_mem : AR ∈ S := by
      refine Finset.mem_union_right _ (Finset.mem_powerset.mpr ?_)
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hxr⟩
      cases x with
      | inl i => simp at hxr
      | inr j => exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hdisj : Disjoint AL AR := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      rcases Finset.mem_filter.mp hxL with ⟨_, hxl⟩
      rcases Finset.mem_filter.mp hxR with ⟨_, hxr⟩
      cases x <;> simp at hxl hxr
    have hunion : AL ∪ AR = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, AL, AR]
      cases x <;> simp
    have hcard : AL.card + AR.card = A.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hsum : (AL.card : ℝ) + (AR.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
    by_cases hcmp : c * (A.card : ℝ) < (AL.card : ℝ)
    · exact ⟨AL, hAL_mem, hAL_sub, hcmp⟩
    · refine ⟨AR, hAR_mem, hAR_sub, ?_⟩
      nlinarith
  · have hLcard : L.card = n := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hRcard : R.card = n := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    calc
      S.card ≤ L.powerset.card + R.powerset.card := Finset.card_union_le _ _
      _ = 2 ^ L.card + 2 ^ R.card := by rw [Finset.card_powerset, Finset.card_powerset]
      _ = 2 ^ n + 2 ^ n := by rw [hLcard, hRcard]
      _ = 2 ^ (n + 1) := by ring
