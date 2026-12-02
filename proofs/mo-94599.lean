import OMAStatements.S_mo_94599
import Mathlib

open OMA.S_mo_94599

open Set
open scoped ContDiff Laplacian

theorem OMA.solution : type_of% @OMA.S_mo_94599.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ Ω F G hΩ u v hs C hC
    let K : Set E := {x ∈ closure Ω | C ≤ v x}
    have hKclosed : IsClosed K := isClosed_closure.isClosed_le continuousOn_const hs.2.2.2.1
    have hKcompact : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded hKclosed (hΩ.2.2.closure.subset fun _ hx => hx.1)
    have hKsub : K ⊆ Ω := by
      intro x hx
      by_contra hnot
      have hfront : x ∈ frontier Ω := ⟨hx.1, fun hi => hnot (interior_subset hi)⟩
      have he := (hs.2.2.2.2.1 x hfront).2
      linarith [hx.2]
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hxMin⟩ :=
        hKcompact.exists_isMinOn hne (hs.2.2.1.mono fun _ hy => hy.1)
      refine ⟨u x, (hs.2.2.2.2.2 x (hKsub hx)).1, ?_⟩
      intro y hy huy
      by_contra! hn
      exact (not_lt_of_ge (hxMin (show y ∈ K from ⟨subset_closure hy, hn.le⟩))) huy
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx _
      by_contra! hn
      exact hne ⟨x, subset_closure hx, hn.le⟩
  · intro h
    let Ω : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    have hp : 0 < Real.pi / 2 := by positivity
    have hab : -(Real.pi / 2) < Real.pi / 2 := by linarith
    have hΩ : Domain Ω := ⟨isOpen_Ioo, isConnected_Ioo hab, Metric.isBounded_Ioo _ _⟩
    obtain ⟨C, ε, hC, hε, hbound⟩ :=
      h ℝ Ω (fun x _ => x) (fun _ y => y) hΩ
    let u : ℝ → ℝ := fun x => (ε / 2) * Real.cos x
    let v : ℝ → ℝ := fun x => (C + 1) * Real.cos x
    have hshape (a : ℝ) : ContDiff ℝ ∞ (fun x => a * Real.cos x) := by fun_prop
    have hode (a x : ℝ) : -(Δ (fun y => a * Real.cos y)) x = a * Real.cos x := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
      rw [deriv_const_mul_field', Real.deriv_cos', deriv_const_mul_field]
      have hs : deriv (fun y : ℝ => -Real.sin y) x = -Real.cos x :=
        (Real.hasDerivAt_sin x).neg.deriv
      rw [hs]
      ring
    have hsolve : Solves Ω (fun x _ => x) (fun _ y => y) u v := by
      refine ⟨(hshape _).contDiffOn, (hshape _).contDiffOn,
        (hshape _).continuous.continuousOn, (hshape _).continuous.continuousOn, ?_, ?_⟩
      · intro x hx
        change x ∈ frontier (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) at hx
        rw [frontier_Ioo hab] at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [u, v, Real.cos_pi_div_two]
      · intro x hx
        have hcos := Real.cos_pos_of_mem_Ioo hx
        exact ⟨mul_pos (by positivity) hcos, mul_pos (by positivity) hcos, hode _ _, hode _ _⟩
    have h0 : (0 : ℝ) ∈ Ω := ⟨by linarith, hp⟩
    have ht := hbound u v hsolve 0 h0 (by simpa [u] using half_lt_self hε)
    norm_num [v] at ht <;> linarith
