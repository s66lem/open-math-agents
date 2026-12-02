import OMAStatements.S_mo_397175
import Mathlib

open OMA.S_mo_397175

theorem OMA.solution : type_of% @OMA.S_mo_397175.main := by
  intro d k A D hD hiff
  rw [← hiff]
  constructor
  · intro h V
    have htp : Continuous (fun W : unitaries d => tensorPower k W.val) := by
      refine continuous_pi fun a => continuous_pi fun b =>
        continuous_finset_prod _ fun r _ => ?_
      exact (continuous_apply (b r)).comp ((continuous_apply (a r)).comp continuous_subtype_val)
    have hf1 : Continuous (fun W : unitaries d => A * tensorPower k W.val) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [Matrix.mul_apply]
      refine continuous_finset_sum _ fun c _ => continuous_const.mul ?_
      exact (continuous_apply b).comp ((continuous_apply c).comp htp)
    have hf2 : Continuous (fun W : unitaries d => tensorPower k W.val * A) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [Matrix.mul_apply]
      refine continuous_finset_sum _ fun c _ => ?_
      exact ((continuous_apply c).comp ((continuous_apply a).comp htp)).mul continuous_const
    have hclosed : IsClosed {W : unitaries d | A * tensorPower k W.val = tensorPower k W.val * A} :=
      isClosed_eq hf1 hf2
    have hsub : D ⊆ {W : unitaries d | A * tensorPower k W.val = tensorPower k W.val * A} := h
    have hall : Set.univ ⊆ {W : unitaries d | A * tensorPower k W.val = tensorPower k W.val * A} := by
      rw [← hD.closure_eq]
      exact hclosed.closure_subset_iff.mpr hsub
    exact hall (Set.mem_univ V)
  · intro h V _
    exact h V
