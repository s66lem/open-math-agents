import OMAStatements.S_mo_369180
import Mathlib

open OMA.S_mo_369180

open Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369180.main) := by
  intro h
  let Z := ZeroAtInftyContinuousMap ℝ ℝ
  have hzero : T (0 : Z) = 0 := by ext x; rfl
  obtain ⟨L, hL⟩ := h (0 : Z) (by
    change ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))
    exact contDiff_const)
  have hsmall := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hL) (c := (1 / 4 : ℝ)) (by norm_num)
  simp only [zero_add, hzero, sub_zero] at hsmall
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  let e : ℝ := r / 2
  have he : 0 < e := by dsimp [e]; positivity
  have her : e < r := by dsimp [e]; linarith
  let f : Z :=
    { toFun := fun x => max 0 (min e (min (x + e) (2 * e - x)))
      continuous_toFun := by fun_prop
      zero_at_infty' := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [(isCompact_Icc (α := ℝ) (a := -e) (b := 2 * e)).compl_mem_cocompact] with x hx
        have hout : x < -e ∨ 2 * e < x := by
          by_contra hn
          apply hx
          change -e ≤ x ∧ x ≤ 2 * e
          push Not at hn
          exact hn
        rcases hout with hx | hx
        · have hn : min e (min (x + e) (2 * e - x)) ≤ 0 :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
          exact (max_eq_left hn).symm
        · have hn : min e (min (x + e) (2 * e - x)) ≤ 0 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
          exact (max_eq_left hn).symm }
  have hf : ‖f‖ ≤ e := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le he.le).mpr
    intro x
    change |max 0 (min e (min (x + e) (2 * e - x)))| ≤ e
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le he.le (min_le_left _ _)
  have hf0 : f 0 = e := by
    change max 0 (min e (min (0 + e) (2 * e - 0))) = e
    rw [zero_add, sub_zero, min_eq_left (show e ≤ 2 * e by linarith), min_self, max_eq_right he.le]
  have hfe : f e = e := by
    change max 0 (min e (min (e + e) (2 * e - e))) = e
    rw [show 2 * e - e = e by ring, min_eq_right (show e ≤ e + e by linarith), min_self, max_eq_right he.le]
  have hfne : f (-e) = 0 := by
    change max 0 (min e (min (-e + e) (2 * e - (-e)))) = 0
    rw [neg_add_cancel, min_eq_left (show 0 ≤ 2 * e - (-e) by linarith), min_eq_right he.le, max_self]
  have hT₁ : T f 0 = e := by
    change f (f 0) = e
    rw [hf0, hfe]
  have hT₂ : T (-f) 0 = 0 := by
    change -f (-f 0) = 0
    rw [hf0, hfne, neg_zero]
  have h₁ := hball f (by simpa [Metric.mem_ball, dist_zero_right] using hf.trans_lt her)
  have h₂ := hball (-f) (by simpa [Metric.mem_ball, dist_zero_right] using hf.trans_lt her)
  have hval₁ := (BoundedContinuousFunction.apply_le_norm (T f - L f) 0).trans h₁
  have hval₂ := (BoundedContinuousFunction.apply_le_norm (T (-f) - L (-f)) 0).trans h₂
  change T f 0 - L f 0 ≤ _ at hval₁
  change T (-f) 0 - L (-f) 0 ≤ _ at hval₂
  rw [hT₁] at hval₁
  rw [hT₂, map_neg, norm_neg] at hval₂
  change 0 - -(L f 0) ≤ _ at hval₂
  linarith
