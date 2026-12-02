import OMAStatements.S_mo_438689
import Mathlib

open MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro hmain
  let S : ℝ → ℝ := fun t => Real.exp (-t)
  let I : ℝ → ℝ := fun _ => 0
  let R : ℝ → ℝ := fun t => 1 - Real.exp (-t)
  have hadm : OMA.S_mo_438689.IsAdmissibleSolution 1 1 1 S I R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      have hS : HasDerivAt S (-Real.exp (-t)) t := by
        simpa [S, Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hI : HasDerivAt I 0 t := hasDerivAt_const t (0 : ℝ)
      have hR : HasDerivAt R (Real.exp (-t)) t := by
        have hr := (hasDerivAt_const t (1 : ℝ)).sub hS
        change HasDerivAt (fun x => 1 - S x) (0 - -Real.exp (-t)) t at hr
        simpa only [zero_sub, neg_neg] using hr
      refine ⟨?_, ?_, ?_⟩
      · convert hS using 1; simp [S, I]
      · convert hI using 1; simp [I]
      · convert hR using 1; simp [S, I]
    · intro t ht
      refine ⟨(Real.exp_pos (-t)).le, le_rfl, ?_⟩
      have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [R]
      linarith
    · simp [S, I, R]
    · have htend : Tendsto S atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hRtend : Tendsto R atTop (nhds 1) := by
        simpa [R] using tendsto_const_nhds.sub htend
      have hItend : Tendsto I atTop (nhds 0) := tendsto_const_nhds
      exact htend.prodMk_nhds (hItend.prodMk_nhds hRtend)
    · simpa [S] using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
    · simpa [I] using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0))
  have heq := hmain 1 1 1 zero_lt_one zero_lt_one zero_lt_one S I R hadm
  have hintI : (∫ t in Set.Ioi (0 : ℝ), I t) = 0 := by simp [I]
  have hintS : (∫ t in Set.Ioi (0 : ℝ), S t) = 1 := by
    simpa [S] using integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
  rw [hintI, hintS] at heq
  norm_num at heq
