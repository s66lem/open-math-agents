import OMAStatements.S_mo_216152
import Mathlib

open OMA.S_mo_216152
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  let r : ℝ := a ^ (-c)
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  let f : ℝ → ℝ := fun x => Real.exp (-x)
  have hi : IntegrableOn (fun x => f (r * x)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff f 0 hr).2
    simpa only [mul_zero, f] using integrableOn_exp_neg_Ioi 0
  refine ⟨fun x => r * f (r * x), ⟨?_, ?_, hi.const_mul r, ?_⟩, ?_⟩
  · exact (by fun_prop : Continuous (fun x => r * Real.exp (-(r * x)))).measurable
  · intro x _
    exact mul_nonneg hr.le (Real.exp_nonneg _)
  · change (∫ x in Ioi (0 : ℝ), r • f (r * x)) = 1
    rw [integral_smul, integral_comp_mul_left_Ioi f 0 hr, mul_zero, smul_smul]
    simp only [mul_inv_cancel₀ hr.ne', one_smul, f, integral_exp_neg_Ioi_zero]
  · intro s hs
    let g : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ)
    have hg : MellinConvergent g s := by
      simpa only [MellinConvergent, g, smul_eq_mul, mul_comm] using
        (Complex.GammaIntegral_convergent hs)
    have he : (r : ℂ) * (r : ℂ) ^ (-s) = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
      calc
        _ = (r : ℂ) ^ (1 + -s) := by
          rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.cpow_one]
        _ = _ := by
          change ((a ^ (-c) : ℝ) : ℂ) ^ (1 + -s) = _
          rw [← Complex.cpow_mul_ofReal_nonneg ha.le (-c)]
          push_cast
          congr 1
          ring
    simp only [Complex.ofReal_mul]
    change MellinConvergent (fun x => (r : ℂ) • g (r * x)) s ∧ _
    refine ⟨((MellinConvergent.comp_mul_left hr).2 hg).const_smul (r : ℂ), ?_⟩
    change mellin (fun x => (r : ℂ) • g (r * x)) s = _
    rw [mellin_const_smul, mellin_comp_mul_left g s hr, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, he, ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hs]
