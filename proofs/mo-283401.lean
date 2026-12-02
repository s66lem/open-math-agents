import OMAStatements.S_mo_283401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  classical
  intro A B _ _ _ _ E w x hw hx0 _ hdeg
  have hne : ∀ a : A, (E.filter (fun e => e.1 = a)).Nonempty := by
    intro a
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := (hdeg a).1
    rw [hemp, Finset.sum_empty] at h0
    norm_num at h0
  have hmin_ex : ∀ a : A, ∃ e ∈ E.filter (fun e => e.1 = a),
      ∀ e' ∈ E.filter (fun e => e.1 = a), w e ≤ w e' :=
    fun a => Finset.exists_min_image _ w (hne a)
  choose best hbest_mem hbest_min using hmin_ex
  have hbest_E : ∀ a : A, best a ∈ E := fun a => (Finset.mem_filter.mp (hbest_mem a)).1
  have hbest_fst : ∀ a : A, (best a).1 = a := fun a => (Finset.mem_filter.mp (hbest_mem a)).2
  have hbest_inj : Function.Injective best := fun a₁ a₂ h => by
    have := congrArg Prod.fst h
    rwa [hbest_fst, hbest_fst] at this
  let s : A → ℝ := fun a => ∑ e ∈ E.filter (fun e => e.1 = a), x e
  have hs_sum : ∑ a : A, s a = ∑ e ∈ E, x e := by
    dsimp [s]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := (Finset.univ : Finset A))
      (fun _ _ => Finset.mem_univ _)]
  have hcost_ge : ∑ a : A, s a * w (best a) ≤ ∑ e ∈ E, x e * w e := by
    have hfib : ∑ e ∈ E, x e * w e = ∑ a : A, ∑ e ∈ E.filter (fun e => e.1 = a), x e * w e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := (Finset.univ : Finset A))
        (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    refine Finset.sum_le_sum fun a _ => ?_
    dsimp [s]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    exact mul_le_mul_of_nonneg_left (hbest_min a e he) (hx0 e (Finset.mem_filter.mp he).1)
  let k : ℕ := Nat.floor (∑ e ∈ E, x e)
  have hk_le_card : k ≤ Fintype.card A := by
    have hsum_le : ∑ e ∈ E, x e ≤ (Fintype.card A : ℝ) := by
      rw [← hs_sum]
      calc
        ∑ a : A, s a ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ => (hdeg a).2
        _ = (Fintype.card A : ℝ) := by simp
    exact Nat.floor_le_of_le (by exact_mod_cast hsum_le)
  let g : Fin (Fintype.card A) → A := fun i => (Fintype.equivFin A).symm (Tuple.sort (fun j => w (best ((Fintype.equivFin A).symm j))) i)
  have hg_bij : Function.Bijective g :=
    (Fintype.equivFin A).symm.bijective.comp (Tuple.sort _).bijective
  have hg_mono : Monotone (fun i => w (best (g i))) :=
    Tuple.monotone_sort (fun j => w (best ((Fintype.equivFin A).symm j)))
  let idxSet : Finset (Fin (Fintype.card A)) := Finset.univ.filter (fun i => i.val < k)
  let T : Finset A := idxSet.image g
  let F : Finset (A × B) := T.image best
  have hidx_card : idxSet.card = k := by
    have hbij : idxSet.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmk hk_le_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injective _ hg_bij.1, hidx_card]
  have hF_card : F.card = k := by
    rw [Finset.card_image_of_injective _ hbest_inj, hT_card]
  refine ⟨F, ?_, ?_, hF_card, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    exact hbest_E a
  · intro a
    refine Finset.card_le_one.mpr ?_
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp he₁).1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp he₂).1 with ⟨a₂, _, rfl⟩
    have h1 : a₁ = a := by simpa [hbest_fst] using (Finset.mem_filter.mp he₁).2
    have h2 : a₂ = a := by simpa [hbest_fst] using (Finset.mem_filter.mp he₂).2
    rw [h1, h2]
  · refine le_trans ?_ hcost_ge
    rw [Finset.sum_image (fun a₁ _ a₂ _ h => hbest_inj h)]
    by_cases hk0 : k = 0
    · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by rw [hT_card, hk0])
      rw [hT0, Finset.sum_empty]
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (by linarith [(hdeg a).1]) (hw (best a) (hbest_E a))
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let i0 : Fin (Fintype.card A) := ⟨k - 1, by omega⟩
      let thr : ℝ := w (best (g i0))
      have hthr_nonneg : 0 ≤ thr := hw _ (hbest_E _)
      have hT_le : ∀ a ∈ T, w (best a) ≤ thr := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        have hilt : i.val < k := (Finset.mem_filter.mp hi).2
        exact hg_mono (show i ≤ i0 by change i.val ≤ k - 1; omega)
      have hTc_ge : ∀ a ∉ T, thr ≤ w (best a) := by
        intro a ha
        rcases hg_bij.2 a with ⟨i, rfl⟩
        have hige : k ≤ i.val := by
          by_contra hlt
          apply ha
          exact Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact hg_mono (show i0 ≤ i by change k - 1 ≤ i.val; omega)
      have hsplit1 : ∑ a : A, s a * w (best a) =
          (∑ a ∈ T, s a * w (best a)) + ∑ a ∈ Finset.univ \ T, s a * w (best a) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
      have hsplit2 : ∑ a : A, s a = (∑ a ∈ T, s a) + ∑ a ∈ Finset.univ \ T, s a := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
      have hbound_in : ∑ a ∈ T, (1 - s a) * w (best a) ≤ ∑ a ∈ T, (1 - s a) * thr := by
        refine Finset.sum_le_sum fun a ha => ?_
        exact mul_le_mul_of_nonneg_left (hT_le a ha) (by linarith [(hdeg a).2])
      have hbound_out : ∑ a ∈ Finset.univ \ T, s a * thr ≤ ∑ a ∈ Finset.univ \ T, s a * w (best a) := by
        refine Finset.sum_le_sum fun a ha => ?_
        exact mul_le_mul_of_nonneg_left (hTc_ge a (Finset.mem_sdiff.mp ha).2) (by linarith [(hdeg a).1])
      have hk_le_sum : (k : ℝ) ≤ ∑ a : A, s a := by
        rw [hs_sum]
        exact Nat.floor_le (Finset.sum_nonneg fun e he => hx0 e he)
      have h1 : (∑ a ∈ T, (1 - s a) * w (best a)) = (∑ a ∈ T, w (best a)) - ∑ a ∈ T, s a * w (best a) := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
      have h2 : (∑ a ∈ T, (1 - s a) * thr) = ((k : ℝ) - ∑ a ∈ T, s a) * thr := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hT_card]
      have h3 : (∑ a ∈ Finset.univ \ T, s a * thr) = (∑ a ∈ Finset.univ \ T, s a) * thr := by
        rw [← Finset.sum_mul]
      rw [h1, h2] at hbound_in
      rw [h3] at hbound_out
      have hdiff_nonneg : 0 ≤ ((∑ a : A, s a) - (k : ℝ)) * thr :=
        mul_nonneg (sub_nonneg.mpr hk_le_sum) hthr_nonneg
      rw [hsplit2, add_sub_right_comm, add_mul, sub_mul] at hdiff_nonneg
      linarith
