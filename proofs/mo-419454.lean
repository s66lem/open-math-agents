import OMAStatements.S_mo_419454
import Mathlib

open OMA.S_mo_419454 in
theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  refine ⟨?_, by norm_num [Zsqrtd.norm], ?_⟩
  · have he : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by rfl
    rw [he]
    exact Ideal.mem_span_singleton_self _
  · intro h
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h
    have hr := congrArg Zsqrtd.re hz
    have hi := congrArg Zsqrtd.im hz
    change z.re * 1 + (-1) * z.im * 3 = 12 at hr
    change z.re * 3 + z.im * 1 = 0 at hi
    omega
