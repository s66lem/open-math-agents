import OMAStatements.S_mo_373147
import Mathlib

open OMA.S_mo_373147 in
theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hn
  letI : NeZero n := ⟨by obtain ⟨k,hk⟩ := hn; omega⟩
  let e := ZMod.finEquiv n
  have h2 : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left
  refine ⟨?_, ?_⟩
  · refine ⟨fun i => e.symm (2 * e i), fun i j => e.symm (e i + e j), ?_, ?_, ?_, ?_⟩
    · intro i j
      exact congrArg e.symm (add_comm (e i) (e j))
    · intro i j hij he
      exact hij (e.injective ((h2.mul_right_inj).mp (e.symm.injective he)))
    · intro i j hij he
      have h : e i + e j = e i + e i := by
        simpa only [two_mul] using e.symm.injective he
      exact hij (e.injective (add_left_cancel h)).symm
    · intro i j l _ _ hjl he
      exact hjl (e.injective (add_left_cancel (e.symm.injective he)))
  · rintro k ⟨cv,ce,_,hc,_,_⟩
    have hi : Function.Injective cv := fun a b hab => by
      by_contra h
      exact hc a b h hab
    simpa using Fintype.card_le_of_injective cv hi
