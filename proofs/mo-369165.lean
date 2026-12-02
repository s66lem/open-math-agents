import OMAStatements.S_mo_369165
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  rintro ⟨g, h⟩
  have hc : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := memLp_const _
  have hp : Function.Periodic (fun _ : ℝ => (1 : ℝ)) 1 := fun _ => rfl
  have hg := h 0 (fun _ => 1) (by simpa using (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume)) hp hc
  have hi : Integrable g volume := by simpa using hg.1
  have hz := hi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs hfin => by
    have hm : MemLp (s.indicator (fun _ => (1 : ℝ))) 2 volume :=
      memLp_indicator_const _ hs _ (Or.inr hfin.ne)
    have he := (h _ (fun _ => 0) hm (fun _ => rfl) (memLp_const _)).2
    have hf : (fun x => g x * (s.indicator (fun _ => (1 : ℝ)) x + 0)) = s.indicator g := by
      funext x
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
    rw [hf, integral_indicator hs] at he
    simpa using he)
  have he : (∫ x : ℝ, g x) = 0 := (integral_congr_ae hz).trans (by simp)
  have h := hg.2
  norm_num [he, integral_const, Measure.real, Real.volume_Ioc] at h
