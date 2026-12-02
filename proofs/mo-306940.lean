import OMAStatements.S_mo_306940
import Mathlib

private lemma analyticRing_noZeroDivisors : NoZeroDivisors OMA.S_mo_306940.analyticRing := by
  refine ⟨fun {f g} hfg => ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨hf, hg⟩
  have hfg_fun : ∀ x : ℝ, f.val x * g.val x = 0 := fun x =>
    congr_fun (congr_arg Subtype.val hfg) x
  have hf_ne : ∃ x₀ : ℝ, f.val x₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (Subtype.ext (funext h0))
  rcases hf_ne with ⟨x₀, hx₀⟩
  have hf_cont : ContinuousAt f.val x₀ := (f.property x₀).continuousAt
  have hnhds : ∀ᶠ x in nhds x₀, f.val x ≠ 0 := hf_cont.eventually_ne hx₀
  have hg_ev : ∀ᶠ x in nhds x₀, g.val x = 0 := by
    filter_upwards [hnhds] with x hx
    exact (mul_eq_zero.1 (hfg_fun x)).resolve_left hx
  have hg_ana : AnalyticOnNhd ℝ g.val Set.univ := fun x _ => g.property x
  have hg_zero : Set.EqOn g.val 0 Set.univ :=
    hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀) hg_ev
  exact hg (Subtype.ext (funext fun x => hg_zero (Set.mem_univ x)))

private lemma comp_add_left (A B C : OMA.S_mo_306940.Op) :
    OMA.S_mo_306940.comp (A + B) C = OMA.S_mo_306940.comp A C + OMA.S_mo_306940.comp B C := by
  unfold OMA.S_mo_306940.comp
  have hterm_add : ∀ i a₁ a₂,
      (C.sum fun j b => OMA.S_mo_306940.term i j (a₁ + a₂) b) =
        (C.sum fun j b => OMA.S_mo_306940.term i j a₁ b) +
          (C.sum fun j b => OMA.S_mo_306940.term i j a₂ b) := by
    intro i a₁ a₂
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold OMA.S_mo_306940.term
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_mul, smul_add, Finsupp.single_add]
  have hterm_zero : ∀ i, (C.sum fun j b => OMA.S_mo_306940.term i j 0 b) = 0 := by
    intro i
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j _
    unfold OMA.S_mo_306940.term
    apply Finset.sum_eq_zero
    intro l _
    simp
  exact Finsupp.sum_add_index' hterm_zero hterm_add

private lemma comp_add_right (A B C : OMA.S_mo_306940.Op) :
    OMA.S_mo_306940.comp A (B + C) = OMA.S_mo_306940.comp A B + OMA.S_mo_306940.comp A C := by
  unfold OMA.S_mo_306940.comp
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm_add : ∀ j b₁ b₂,
      OMA.S_mo_306940.term i j (A i) (b₁ + b₂) =
        OMA.S_mo_306940.term i j (A i) b₁ + OMA.S_mo_306940.term i j (A i) b₂ := by
    intro j b₁ b₂
    unfold OMA.S_mo_306940.term
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_add, mul_add, smul_add, Finsupp.single_add]
  have hterm_zero : ∀ j, OMA.S_mo_306940.term i j (A i) 0 = 0 := by
    intro j
    unfold OMA.S_mo_306940.term
    apply Finset.sum_eq_zero
    intro l _
    simp [map_zero]
  exact Finsupp.sum_add_index' hterm_zero hterm_add

private lemma coeff_eq_zero_of_gt_order (A : OMA.S_mo_306940.Op) {d : ℕ}
    (hd : OMA.S_mo_306940.order A < d) : A d = 0 := by
  by_contra hne
  have hmem : d ∈ A.support := Finsupp.mem_support_iff.2 hne
  have hle : d ≤ OMA.S_mo_306940.order A := Finset.le_sup (f := id) hmem
  omega

private lemma coeff_order_ne_zero {A : OMA.S_mo_306940.Op} (hA : A ≠ 0) :
    A (OMA.S_mo_306940.order A) ≠ 0 := by
  have hne : A.support.Nonempty := Finsupp.support_nonempty_iff.2 hA
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup A.support hne id
  have : OMA.S_mo_306940.order A = m := hmax
  rw [this]
  exact Finsupp.mem_support_iff.1 hm

private lemma term_apply_gt {i j d : ℕ} (a b : OMA.S_mo_306940.analyticRing) (h : i + j < d) :
    OMA.S_mo_306940.term i j a b d = 0 := by
  unfold OMA.S_mo_306940.term
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [Finsupp.single_apply, if_neg (by omega)]

private lemma term_apply_add (i j : ℕ) (a b : OMA.S_mo_306940.analyticRing) :
    OMA.S_mo_306940.term i j a b (i + j) = a * b := by
  unfold OMA.S_mo_306940.term
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro l hl hl0
    rw [Finset.mem_range] at hl
    rw [Finsupp.single_apply, if_neg (by omega)]
  · simp

private lemma comp_apply_gt (A B : OMA.S_mo_306940.Op) {d : ℕ}
    (hd : OMA.S_mo_306940.order A + OMA.S_mo_306940.order B < d) :
    OMA.S_mo_306940.comp A B d = 0 := by
  unfold OMA.S_mo_306940.comp
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have hi' : i ≤ OMA.S_mo_306940.order A := Finset.le_sup (f := id) hi
  have hj' : j ≤ OMA.S_mo_306940.order B := Finset.le_sup (f := id) hj
  exact term_apply_gt _ _ (by omega)

private lemma comp_apply_add (A B : OMA.S_mo_306940.Op) :
    OMA.S_mo_306940.comp A B (OMA.S_mo_306940.order A + OMA.S_mo_306940.order B) =
      A (OMA.S_mo_306940.order A) * B (OMA.S_mo_306940.order B) := by
  by_cases hA : A = 0
  · subst hA; simp [OMA.S_mo_306940.comp]
  by_cases hB : B = 0
  · subst hB; simp [OMA.S_mo_306940.comp]
  unfold OMA.S_mo_306940.comp
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single (OMA.S_mo_306940.order A)]
  · rw [Finsupp.sum, Finsupp.finset_sum_apply]
    rw [Finset.sum_eq_single (OMA.S_mo_306940.order B)]
    · exact term_apply_add _ _ _ _
    · intro j hj hjne
      have hjle : j ≤ OMA.S_mo_306940.order B := Finset.le_sup (f := id) hj
      exact term_apply_gt _ _ (by omega)
    · intro hnot
      exact absurd (Finsupp.mem_support_iff.2 (coeff_order_ne_zero hB)) hnot
  · intro i hi hine
    have hile : i ≤ OMA.S_mo_306940.order A := Finset.le_sup (f := id) hi
    rw [Finsupp.sum, Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ OMA.S_mo_306940.order B := Finset.le_sup (f := id) hj
    exact term_apply_gt _ _ (by omega)
  · intro hnot
    exact absurd (Finsupp.mem_support_iff.2 (coeff_order_ne_zero hA)) hnot

private lemma order_comp {A B : OMA.S_mo_306940.Op} (hA : A ≠ 0) (hB : B ≠ 0) :
    OMA.S_mo_306940.order (OMA.S_mo_306940.comp A B) =
      OMA.S_mo_306940.order A + OMA.S_mo_306940.order B := by
  haveI : NoZeroDivisors OMA.S_mo_306940.analyticRing := analyticRing_noZeroDivisors
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    by_contra hgt
    push Not at hgt
    exact Finsupp.mem_support_iff.1 hd (comp_apply_gt A B hgt)
  · apply Finset.le_sup (f := id)
    rw [Finsupp.mem_support_iff, comp_apply_add]
    exact mul_ne_zero (coeff_order_ne_zero hA) (coeff_order_ne_zero hB)

private lemma comp_ne_zero {A B : OMA.S_mo_306940.Op} (hA : A ≠ 0) (hB : B ≠ 0) :
    OMA.S_mo_306940.comp A B ≠ 0 := by
  haveI : NoZeroDivisors OMA.S_mo_306940.analyticRing := analyticRing_noZeroDivisors
  intro h0
  have h := congr_arg (fun f : OMA.S_mo_306940.Op =>
    f (OMA.S_mo_306940.order A + OMA.S_mo_306940.order B)) h0
  rw [comp_apply_add] at h
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h
  exact mul_ne_zero (coeff_order_ne_zero hA) (coeff_order_ne_zero hB) h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306940.main) := by
  haveI : NoZeroDivisors OMA.S_mo_306940.analyticRing := analyticRing_noZeroDivisors
  rintro ⟨A, B, hordA, hordB, hAB, hbraid⟩
  have hA0 : A ≠ 0 := by rintro rfl; simp [OMA.S_mo_306940.order] at hordA
  have hB0 : B ≠ 0 := by rintro rfl; simp [OMA.S_mo_306940.order] at hordB
  have hord_eq : OMA.S_mo_306940.order A = OMA.S_mo_306940.order B := by
    have h1 := congr_arg OMA.S_mo_306940.order hbraid
    rw [order_comp hA0 (comp_ne_zero hB0 hA0), order_comp hB0 hA0,
      order_comp hB0 (comp_ne_zero hA0 hB0), order_comp hA0 hB0] at h1
    omega
  set m : ℕ := OMA.S_mo_306940.order A
  have hmB : OMA.S_mo_306940.order B = m := hord_eq.symm
  have ha_ne : A m ≠ 0 := coeff_order_ne_zero hA0
  have hb_ne : B m ≠ 0 := by rw [← hmB]; exact coeff_order_ne_zero hB0
  have hlead_eq : A m = B m := by
    have h := congr_arg (fun f : OMA.S_mo_306940.Op => f (m + (m + m))) hbraid
    have h1 : OMA.S_mo_306940.comp A (OMA.S_mo_306940.comp B A) (m + (m + m)) =
        A m * (B m * A m) := by
      have ho : OMA.S_mo_306940.order (OMA.S_mo_306940.comp B A) = m + m := by
        rw [order_comp hB0 hA0, hmB]
      have hba : OMA.S_mo_306940.comp B A (m + m) = B m * A m := by
        have := comp_apply_add B A
        rwa [hmB] at this
      have := comp_apply_add A (OMA.S_mo_306940.comp B A)
      rwa [ho, hba] at this
    have h2 : OMA.S_mo_306940.comp B (OMA.S_mo_306940.comp A B) (m + (m + m)) =
        B m * (A m * B m) := by
      have ho : OMA.S_mo_306940.order (OMA.S_mo_306940.comp A B) = m + m := by
        rw [order_comp hA0 hB0, hmB]
      have hab : OMA.S_mo_306940.comp A B (m + m) = A m * B m := by
        have := comp_apply_add A B
        rwa [hmB] at this
      have := comp_apply_add B (OMA.S_mo_306940.comp A B)
      rwa [hmB, ho, hab] at this
    rw [h1, h2] at h
    have hfac : A m * B m * (A m - B m) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left (mul_ne_zero ha_ne hb_ne))
  let h : OMA.S_mo_306940.Op := B - A
  have hh0 : h ≠ 0 := sub_ne_zero.2 hAB.symm
  have hB_eq : B = A + h := by simp [h]
  set k : ℕ := OMA.S_mo_306940.order h
  have hk_lt : k < m := by
    have hle : k ≤ m := by
      apply Finset.sup_le
      intro d hd
      by_contra hgt
      push Not at hgt
      have hAd : A d = 0 := coeff_eq_zero_of_gt_order A hgt
      have hBd : B d = 0 := coeff_eq_zero_of_gt_order B (hmB.symm ▸ hgt)
      have hhd : h d = 0 := by simp [h, hAd, hBd]
      exact Finsupp.mem_support_iff.1 hd hhd
    have hne_m : k ≠ m := by
      intro hkm
      have hhm : h m = 0 := by simp [h, hlead_eq]
      exact coeff_order_ne_zero hh0 (show h k = 0 from hkm.symm ▸ hhm)
    omega
  have hh_ne : h k ≠ 0 := coeff_order_ne_zero hh0
  simp only [hB_eq, comp_add_left, comp_add_right] at hbraid
  have heval := congr_arg (fun f : OMA.S_mo_306940.Op => f (m + (m + k))) hbraid
  simp only [Finsupp.add_apply] at heval
  have h1 : OMA.S_mo_306940.comp A (OMA.S_mo_306940.comp h A) (m + (m + k)) = A m * (h k * A m) := by
    have ho : OMA.S_mo_306940.order (OMA.S_mo_306940.comp h A) = k + m := order_comp hh0 hA0
    have hha : OMA.S_mo_306940.comp h A (k + m) = h k * A m := comp_apply_add h A
    have := comp_apply_add A (OMA.S_mo_306940.comp h A)
    rw [ho, hha] at this
    simpa [Nat.add_comm k m] using this
  have h2 : OMA.S_mo_306940.comp A (OMA.S_mo_306940.comp A h) (m + (m + k)) = A m * (A m * h k) := by
    have ho : OMA.S_mo_306940.order (OMA.S_mo_306940.comp A h) = m + k := order_comp hA0 hh0
    have hah : OMA.S_mo_306940.comp A h (m + k) = A m * h k := comp_apply_add A h
    have := comp_apply_add A (OMA.S_mo_306940.comp A h)
    rwa [ho, hah] at this
  have h3 : OMA.S_mo_306940.comp h (OMA.S_mo_306940.comp A A) (m + (m + k)) = h k * (A m * A m) := by
    have ho : OMA.S_mo_306940.order (OMA.S_mo_306940.comp A A) = m + m := order_comp hA0 hA0
    have haa : OMA.S_mo_306940.comp A A (m + m) = A m * A m := comp_apply_add A A
    have := comp_apply_add h (OMA.S_mo_306940.comp A A)
    rw [ho, haa] at this
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have h4 : OMA.S_mo_306940.comp h (OMA.S_mo_306940.comp A h) (m + (m + k)) = 0 := by
    apply comp_apply_gt h (OMA.S_mo_306940.comp A h)
    rw [order_comp hA0 hh0]
    omega
  rw [h1, h2, h3, h4] at heval
  have hzero : A m * A m * h k = 0 := by
    linear_combination -heval
  exact mul_ne_zero (mul_ne_zero ha_ne ha_ne) hh_ne hzero
