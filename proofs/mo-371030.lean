import OMAStatements.S_mo_371030

open OMA.S_mo_371030

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x; simp [S]
  · exact ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
  · intro x
    induction x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp [S]⟩
    | coe n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n, by simp [S, Nat.cast_succ]⟩
  · exact add_zero
  · intro x y; exact (add_assoc x y 1).symm
  · exact mul_zero
  · intro x y; simp [S, mul_add]
  · intro a; exact ⟨⊤, by simp [S]⟩
