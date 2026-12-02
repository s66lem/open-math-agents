import OMAStatements.S_mo_60418

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60418.main) := by
  intro h
  let P : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hnn : ∀ s : Fin 2, 0 ≤ P s := by
    intro s
    fin_cases s <;> norm_num [P]
  have hsum : ∑ s : Fin 2, P s = 1 := by
    simp [Fin.sum_univ_two, P]
    norm_num
  have hle := h (Fin 2) P hnn hsum 1 (1 / 2)
  have hlhs :
      (∑ ω : Fin 1 → Fin 2,
        if (1 / 2 : ℝ) < ∑ s : Fin 2, if ∀ j : Fin 1, ω j ≠ s then P s else 0 then
          ∏ j : Fin 1, P (ω j)
        else 0) = 1 / 4 := by
    have heq : (∑ ω : Fin 1 → Fin 2,
        if (1 / 2 : ℝ) < ∑ s : Fin 2, if ∀ j : Fin 1, ω j ≠ s then P s else 0 then
          ∏ j : Fin 1, P (ω j)
        else 0) =
      (∑ a : Fin 2,
        if (1 / 2 : ℝ) < ∑ s : Fin 2, if a ≠ s then P s else 0 then P a else 0) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun ω => ?_
      simp [Unique.forall_iff, Finset.prod_unique]
    rw [heq, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, P]
    norm_num
  have hrhs :
      (∑ ω : Fin 1 → Fin 2,
        if (1 / 2 : ℝ) < ∑ s : Fin 2, if ∀ j : Fin 1, ω j ≠ s then (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) else 0 then
          ∏ _j : Fin 1, (1 : ℝ) / (Fintype.card (Fin 2) : ℝ)
        else 0) = 0 := by
    have heq : (∑ ω : Fin 1 → Fin 2,
        if (1 / 2 : ℝ) < ∑ s : Fin 2, if ∀ j : Fin 1, ω j ≠ s then (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) else 0 then
          ∏ _j : Fin 1, (1 : ℝ) / (Fintype.card (Fin 2) : ℝ)
        else 0) =
      (∑ a : Fin 2,
        if (1 / 2 : ℝ) < ∑ s : Fin 2, if a ≠ s then (1 : ℝ) / 2 else 0 then (1 : ℝ) / 2 else 0) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun ω => ?_
      simp [Unique.forall_iff, Finset.prod_unique]
    rw [heq, Fin.sum_univ_two]
    simp [Fin.sum_univ_two]
  linarith
