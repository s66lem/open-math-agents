import OMAStatements.S_mo_142323
import Mathlib

open MeasureTheory OMA.S_mo_142323

private lemma W1_dirac (a b : ℝ) : W1 (Measure.dirac a) (Measure.dirac b) = |a - b| := by
  unfold W1
  have hmem : |a - b| ∈ {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ z, g z ∂Measure.dirac a) - (∫ z, g z ∂Measure.dirac b)|} := by
    refine ⟨id, LipschitzWith.id, ?_⟩
    simp [integral_dirac]
  have hbdd : BddAbove {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ z, g z ∂Measure.dirac a) - (∫ z, g z ∂Measure.dirac b)|} := by
    refine ⟨|a - b|, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    simp only [integral_dirac]
    have hdist := hg.dist_le_mul a b
    simpa [Real.dist_eq] using hdist
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨|a - b|, hmem⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  simp only [integral_dirac]
  have hdist := hg.dist_le_mul a b
  simpa [Real.dist_eq] using hdist

theorem OMA.solution : type_of% @OMA.S_mo_142323.main := by
  intro M κ hM hκ0 hκ1
  let ε : ℝ := (1 - κ) * M / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    nlinarith
  let m : ℝ → Measure ℝ := fun x => if x = ε then Measure.dirac ε else Measure.dirac 0
  have hmeas : ∀ A : Set ℝ, Measurable (fun x : ℝ => m x A) := by
    intro A
    have hfun : (fun x : ℝ => m x A) =
        Set.piecewise ({ε} : Set ℝ) (fun _ => Measure.dirac ε A) (fun _ => Measure.dirac 0 A) := by
      funext x
      by_cases hx : x = ε <;> simp [m, Set.piecewise, hx]
    rw [hfun]
    exact Measurable.piecewise (measurableSet_singleton ε) measurable_const measurable_const
  refine ⟨m, ?_, ?_, Measure.dirac 0, Measure.dirac ε, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp [m]
    split_ifs <;> infer_instance
  · intro x y hxy
    have hdist_pos : 0 < dist x y := lt_of_lt_of_le hM hxy
    have hW1_le : W1 (m x) (m y) ≤ ε := by
      dsimp [m]
      split_ifs <;> rw [W1_dirac]
      · simp [le_of_lt hε_pos]
      · simp [abs_of_pos hε_pos]
      · simp [abs_of_pos hε_pos]
      · simp [le_of_lt hε_pos]
    have hdiv : W1 (m x) (m y) / dist x y ≤ (1 - κ) / 2 := by
      calc W1 (m x) (m y) / dist x y
          ≤ ε / dist x y := div_le_div_of_nonneg_right hW1_le (le_of_lt hdist_pos)
        _ ≤ ε / M := div_le_div_of_nonneg_left (le_of_lt hε_pos) hM hxy
        _ = (1 - κ) / 2 := by
            dsimp [ε]
            field_simp [ne_of_gt hM]
    linarith
  · intro A _
    rw [lintegral_dirac' _ (hmeas A)]
    simp [m, ne_of_lt hε_pos]
  · intro A _
    rw [lintegral_dirac' _ (hmeas A)]
    simp [m]
  · intro hEq
    have hval := congrArg (fun μ : Measure ℝ => μ {0}) hEq
    simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), ne_of_gt hε_pos] at hval
  · rw [W1_dirac]
    simpa [abs_of_pos hε_pos] using hε_pos
