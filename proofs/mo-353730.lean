import OMAStatements.S_mo_353730

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_353730.X, OMA.S_mo_353730.Eigenvalues, Matrix.mul_apply, Fin.sum_univ_two,
        sq]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_353730.Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 : {ω : ℝ × ℝ | (1 : OMA.S_mo_353730.Mat) = 1} = Set.univ := by ext; simp
    have h2 : {ω : ℝ × ℝ | OMA.S_mo_353730.Swap * (1 : OMA.S_mo_353730.Mat) = 1} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, mul_one]
      intro h
      have h00 : (0 : ℂ) = 1 := by
        simpa [OMA.S_mo_353730.Swap] using congr_fun (congr_fun h 0) 0
      exact zero_ne_one h00
    rw [h1, h2, measure_univ, measure_empty]
    exact one_ne_zero
