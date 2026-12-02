import OMAStatements.S_mo_387310

open MeasureTheory OMA.S_mo_387310
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_387310.main := by
  intro d s c _ _ u x g μ K h1 h2
  have hpw : ∀ y : EuclideanSpace ℝ (Fin d),
      -((∑ i, (g x i) ^ 2 - ∑ i, (g y i) ^ 2) * K y) / 2 =
      -(∑ i, g x i * ((g x i - g y i) * K y)) + (∑ i, (g x i - g y i) ^ 2) * K y / 2 := by
    intro y
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hint1 : Integrable (fun y => ∑ i, g x i * ((g x i - g y i) * K y)) μ :=
    integrable_finsetSum _ fun i _ => (h1 i).const_mul (g x i)
  have hint2 : Integrable (fun y => (∑ i, (g x i - g y i) ^ 2) * K y) μ := by
    simpa only [Finset.sum_mul] using integrable_finsetSum _ fun i _ => h2 i
  have hL : -fractionalLaplacian s c (fun y => ∑ i, (g y i) ^ 2) x / 2 =
      ∫ y, -((∑ i, (g x i) ^ 2 - ∑ i, (g y i) ^ 2) * K y) / 2 ∂μ := by
    simp only [fractionalLaplacian, integral_div, integral_neg]; rfl
  rw [hL]
  simp_rw [hpw]
  have hneg : Integrable (fun y => -(∑ i, g x i * ((g x i - g y i) * K y))) μ :=
    hint1.neg
  have hdiv : Integrable (fun y => (∑ i, (g x i - g y i) ^ 2) * K y / 2) μ :=
    hint2.div_const 2
  rw [show (∫ y, -(∑ i, g x i * ((g x i - g y i) * K y)) +
      (∑ i, (g x i - g y i) ^ 2) * K y / 2 ∂μ) =
      (∫ y, -(∑ i, g x i * ((g x i - g y i) * K y)) ∂μ) +
      (∫ y, (∑ i, (g x i - g y i) ^ 2) * K y / 2 ∂μ) from integral_add hneg hdiv]
  rw [integral_neg, integral_div, integral_finsetSum _ (fun i _ => (h1 i).const_mul (g x i))]
  simp only [integral_const_mul, fractionalLaplacian]; rfl
