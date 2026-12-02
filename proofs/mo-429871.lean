import OMAStatements.S_mo_429871
import Mathlib

open OMA.S_mo_429871 in
theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hc x
  have hle : liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  have hlt (hx : x ∈ C) : liveNeighbours C x < C.card := by
    unfold liveNeighbours
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hmem := Finset.mem_filter.mp (he.symm ▸ hx)
    exact hmem.2.1 rfl
  rintro (⟨hx, h2 | h3⟩ | ⟨_, h3⟩)
  · have := hlt hx
    omega
  · omega
  · omega
