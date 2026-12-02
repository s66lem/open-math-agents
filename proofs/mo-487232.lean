import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  let g := fun x => (x, u x)
  have hg : Continuous g := continuous_id.prodMk hu
  have he : g '' Set.univ = {p | p.2 = u p.1} := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      rfl
    · intro hp
      exact ⟨p.1, Set.mem_univ _, Prod.ext rfl hp.symm⟩
  rw [← he]
  exact isPathConnected_univ.image hg
