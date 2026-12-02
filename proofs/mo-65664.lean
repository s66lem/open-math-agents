import OMAStatements.S_mo_65664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a,b,c,d,?_⟩
    have h' : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = n := by
      rw [h, Int.toNat_of_nonneg hn]
    push_cast at h'
    exact h'.symm
  · rintro ⟨a,b,c,d,rfl⟩
    positivity
