import OMAStatements.S_mo_322192
import Mathlib

open MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  intro hmain
  let μ : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
  haveI : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let B : Set ℝ := {0}
  have hBmeas : MeasurableSet B := measurableSet_singleton 0
  have hμB : μ B = (1 / 2 : ENNReal) := by
    simp [μ, B, Measure.dirac_apply' _ hBmeas]
  have hrealB : μ.real B = 1 / 2 := by
    simp [Measure.real, hμB]
  rcases hmain ℝ μ B hBmeas (by linarith) (by linarith) with ⟨δ, hδpos, _, p, hp⟩
  have htend : Tendsto (fun ε : ℝ => ε * p.eval ε) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ => ε * p.eval ε) := continuous_id.mul p.continuous
    simpa using hc.tendsto 0
  have hev := (Metric.tendsto_nhds.mp htend) (1 / 4 : ℝ) (by norm_num)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨η, hηpos, hη⟩
  let ε : ℝ := min (min δ (1 / 2)) (η / 2)
  have hεpos : 0 < ε := by positivity
  have hεleδ : ε ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεlt1 : ε < 1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have hεltη : dist ε 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsmall : |ε * p.eval ε| < 1 / 4 := by
    simpa [Real.dist_eq] using hη hεltη
  have hblow_eq : OMA.S_mo_322192.blowup B ε = Metric.closedBall (0 : ℝ) ε := by
    ext x
    simp [OMA.S_mo_322192.blowup, B, Metric.infDist_singleton, Metric.mem_closedBall]
  have h0in : (0 : ℝ) ∈ OMA.S_mo_322192.blowup B ε := by
    rw [hblow_eq]
    exact Metric.mem_closedBall_self hεpos.le
  have h1notin : (1 : ℝ) ∉ OMA.S_mo_322192.blowup B ε := by
    rw [hblow_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_one]
    linarith
  have hmeas_blow : MeasurableSet (OMA.S_mo_322192.blowup B ε) := by
    rw [hblow_eq]
    exact measurableSet_closedBall
  have hμblow : μ (OMA.S_mo_322192.blowup B ε) = (1 / 2 : ENNReal) := by
    simp [μ, Measure.dirac_apply' _ hmeas_blow, h0in, h1notin]
  have hreal_blow : μ.real (OMA.S_mo_322192.blowup B ε) = 1 / 2 := by
    simp [Measure.real, hμblow]
  have hbound := hp ε hεpos hεleδ
  rw [hreal_blow] at hbound
  have hle : ε * p.eval ε ≤ |ε * p.eval ε| := le_abs_self _
  linarith
