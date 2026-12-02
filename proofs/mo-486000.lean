import OMAStatements.S_mo_486000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486000.main := by
  intro p hp hp5 h
  obtain ⟨x, y, z, hxyz, heq⟩ := h p hp (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  have hx : x ≠ 0 := fun hx0 => hxyz (by simp [hx0])
  have hy : y ≠ 0 := fun hy0 => hxyz (by simp [hy0])
  have hz : z ≠ 0 := fun hz0 => hxyz (by simp [hz0])
  rw [ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one hy,
    ZMod.pow_card_sub_one_eq_one hz] at heq
  have h10 : (1 : ZMod p) = 0 := by linear_combination heq
  exact one_ne_zero h10
