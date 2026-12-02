import OMAStatements.S_mo_402181

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  refine ⟨?_, by nlinarith [sq_nonneg (w t * ((w t) ^ 2 - y))]⟩
  have h1 : HasDerivAt (fun s => (w s) ^ 2 - y)
      (2 * (w t) ^ (2 - 1) * (-4 * w t * ((w t) ^ 2 - y))) t :=
    (hw.pow 2).sub_const y
  have h2 := h1.pow 2
  have heq : (↑(2 : ℕ) : ℝ) * ((w t) ^ 2 - y) ^ (2 - 1) *
      (2 * (w t) ^ (2 - 1) * (-4 * w t * ((w t) ^ 2 - y))) =
      -16 * (w t) ^ 2 * ((w t) ^ 2 - y) ^ 2 := by
    push_cast
    ring
  rwa [heq] at h2
