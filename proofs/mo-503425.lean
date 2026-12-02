import OMAStatements.S_mo_503425
import Mathlib

open OMA.S_mo_503425 in
theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  rintro ⟨inc, rS, rL, _, _, hL, hcomm⟩
  have hcenter (c : ℝ) (hc : c ∈ centers) : centers ∩ Metric.ball c 1 = centers := by
    apply Set.inter_eq_left.mpr
    intro x hx
    simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;>
      norm_num [Metric.mem_ball, Real.dist_eq]
  have hall (U : SmallCover) : U.val = centers := by
    obtain ⟨c, hc, he⟩ := U.property
    exact he.trans (hcenter c hc)
  let U : SmallCover := ⟨centers, ⟨-(1/4), by norm_num [centers], (hcenter _ (by norm_num [centers])).symm⟩⟩
  have hfix : rS U = U := Subtype.ext ((hall _).trans (hall _).symm)
  have he := hcomm U
  rw [hfix] at he
  have hs : (fun x : ℝ => -x) '' (inc U).val ⊆ (inc U).val := by
    exact (congrArg Subtype.val he).symm ▸ hL (inc U)
  obtain ⟨c, hc, hcEq⟩ := (inc U).property
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · have hm : (-1 : ℝ) ∈ (inc U).val := by
      rw [hcEq]; norm_num [augmented, Metric.mem_ball, Real.dist_eq]
    have := hs ⟨-1, hm, (by norm_num : -(-1 : ℝ) = 1)⟩
    change (1 : ℝ) ∈ (inc U).val at this
    rw [hcEq] at this
    norm_num [Metric.mem_ball, Real.dist_eq] at this
  · have hm : (1 : ℝ) ∈ (inc U).val := by
      rw [hcEq]; norm_num [augmented, Metric.mem_ball, Real.dist_eq]
    have := hs ⟨1, hm, (by norm_num : -(1 : ℝ) = -1)⟩
    change (-1 : ℝ) ∈ (inc U).val at this
    rw [hcEq] at this
    norm_num [Metric.mem_ball, Real.dist_eq] at this
