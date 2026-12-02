import OMAStatements.S_mo_207370
import Mathlib

open OMA.S_mo_207370
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_207370.main := by
  intro I hI k G _ _ hk _ _ hG _ F₁ F₂ h₁ h₂
  have hkm (y : ℝ) (hy : y ∈ I) : AntitoneOn (fun x => k x y) I := by
    have hd := (hk y hy).1
    refine antitoneOn_of_deriv_nonpos hI hd.continuousOn (fun x hx =>
      DifferentiableAt.differentiableWithinAt
        ((hd x (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx))) ?_
    intro x hx
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact ((hk y hy).2 x (interior_subset hx)).le
  have hf (F : ℝ → ℝ) (hF : IsSolution I k G F) : ∀ x ∈ I, F x = G 0 := by
    obtain ⟨_, hnonneg, hint, hEq⟩ := hF
    have hm : AntitoneOn F I := by
      intro x hx y hy hxy
      rw [hEq x hx, hEq y hy]
      apply hG
      apply integral_mono_ae (hint y hy) (hint x hx)
      filter_upwards [ae_restrict_mem hI.ordConnected.measurableSet] with z hz
      exact mul_le_mul_of_nonneg_right (hkm z hz hx hy hxy) (hnonneg z hz)
    intro x hx
    rw [hEq x hx]
    congr 1
    calc
      _ = ∫ y in I, (0 : ℝ) := by
        apply setIntegral_congr_fun hI.ordConnected.measurableSet
        intro y hy
        change k x y * derivWithin F I y = 0
        rw [le_antisymm (hm.derivWithin_nonpos (x := y)) (hnonneg y hy), mul_zero]
      _ = 0 := by simp
  intro x hx
  exact (hf F₁ h₁ x hx).trans (hf F₂ h₂ x hx).symm
