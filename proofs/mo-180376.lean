import OMAStatements.S_mo_180376
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    apply Prod.ext
    · simp only [OMA.S_mo_180376.op, smul_add, ← mul_smul, add_assoc]
      rw [mul_comm c.2 b.2, mul_comm c.2 a.2]
    · simp only [OMA.S_mo_180376.op, mul_assoc]
  · intro a b
    apply Prod.ext
    · simp only [OMA.S_mo_180376.op, add_comm]
    · simp only [OMA.S_mo_180376.op, mul_comm]
  · intro a
    constructor <;> apply Prod.ext <;> simp [OMA.S_mo_180376.op]
