import OMAStatements.S_mo_343150
import Mathlib

open OMA.S_mo_343150

theorem OMA.solution : type_of% @OMA.S_mo_343150.main := by
  classical
  intro M _ _ h
  obtain ⟨F, hF⟩ := h
  have hex (x : M) : ∃ f g : ↥F, (f : M) * x = g := by
    obtain ⟨s, hs⟩ := hF ![1, x]
    obtain ⟨f, hf, he⟩ := hs 0
    obtain ⟨g, hg, hx⟩ := hs 1
    have hs₁ : s * f = 1 := he.symm
    have hs₂ : s * g = x := hx.symm
    have hfs : f * s = 1 := by
      apply mul_left_cancel (a := s)
      rw [← mul_assoc, hs₁, one_mul, mul_one]
    exact ⟨⟨f, hf⟩, ⟨g, hg⟩, by rw [← hs₂, ← mul_assoc, hfs, one_mul]⟩
  have hex' (x : M) : ∃ fg : ↥F × ↥F, (fg.1 : M) * x = fg.2 := by
    obtain ⟨f, g, hfg⟩ := hex x
    exact ⟨(f,g), hfg⟩
  let enc (x : M) := (hex' x).choose
  refine Finite.of_injective enc ?_
  intro x y he
  have hx := (hex' x).choose_spec
  have hy := (hex' y).choose_spec
  change ((enc x).1 : M) * x = (enc x).2 at hx
  change ((enc y).1 : M) * y = (enc y).2 at hy
  rw [he] at hx
  exact mul_left_cancel (hx.trans hy.symm)
