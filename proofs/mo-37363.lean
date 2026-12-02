import OMAStatements.S_mo_37363

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro hall
  let g : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  let f : ℝ → ℕ → ℝ := fun x n =>
    if n = 0 then 1 - (1 + x ^ 2)⁻¹ else if n = 1 then (1 + x ^ 2)⁻¹ else 0
  have hg : OMA.S_mo_37363.IsProbSeq g := by
    refine ⟨fun n => by dsimp [g]; split_ifs <;> norm_num, ?_⟩
    simp [g]
  have hf_prob : ∀ x : ℝ, OMA.S_mo_37363.IsProbSeq (f x) := by
    intro x
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hle1 : (1 + x ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      nlinarith [sq_nonneg x]
    refine ⟨fun n => ?_, ?_⟩
    · dsimp [f]
      split_ifs
      · linarith
      · positivity
      · norm_num
    · have hfin : (∑' n : ℕ, f x n) = ∑ n ∈ ({0, 1} : Finset ℕ), f x n := by
        apply tsum_eq_sum
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [f, hn.1, hn.2]
      rw [hfin]
      simp [f]
  have hcontInv : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀
      (fun x => show (1 + x ^ 2 : ℝ) ≠ 0 by positivity)
  have hf_cont : ∀ n : ℕ, Continuous (fun x => f x n) := by
    intro n
    dsimp [f]
    split_ifs
    · exact continuous_const.sub hcontInv
    · exact hcontInv
    · exact continuous_const
  obtain ⟨μ, hμ_prob, _, hμ_min⟩ := hall g f hg hf_prob hf_cont
  haveI : IsProbabilityMeasure μ := hμ_prob
  have hcost_eq : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      OMA.S_mo_37363.cost g f ν = 2 * ∫ x, (1 + x ^ 2)⁻¹ ∂ν := by
    intro ν _
    unfold OMA.S_mo_37363.cost OMA.S_mo_37363.mixed
    have hint : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) ν := by
      refine Integrable.of_bound hcontInv.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [inv_le_one_iff₀]
      right
      nlinarith [sq_nonneg x]
    have hfin : (∑' n : ℕ, |g n - ∫ x, f x n ∂ν|) =
        ∑ n ∈ ({0, 1} : Finset ℕ), |g n - ∫ x, f x n ∂ν| := by
      apply tsum_eq_sum
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [g, f, hn.1, hn.2]
    rw [hfin, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have h0 : ∫ x, f x 0 ∂ν = 1 - ∫ x, (1 + x ^ 2)⁻¹ ∂ν := by
      simp only [f, ↓reduceIte]
      rw [integral_sub (integrable_const 1) hint, integral_const]
      simp
    have h1 : ∫ x, f x 1 ∂ν = ∫ x, (1 + x ^ 2)⁻¹ ∂ν := by
      simp [f]
    have hnonneg : 0 ≤ ∫ x, (1 + x ^ 2)⁻¹ ∂ν :=
      integral_nonneg fun x => by positivity
    rw [h0, h1]
    simp only [g, ↓reduceIte, one_ne_zero]
    rw [show (1 : ℝ) - (1 - ∫ x, (1 + x ^ 2)⁻¹ ∂ν) = ∫ x, (1 + x ^ 2)⁻¹ ∂ν by ring,
      zero_sub, abs_neg, abs_of_nonneg hnonneg]
    ring
  have hμ_pos : 0 < OMA.S_mo_37363.cost g f μ := by
    rw [hcost_eq μ]
    have hunion : (⋃ k : ℕ, Set.Icc (-(k : ℝ)) k) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      exact ⟨k, neg_le_of_abs_le hk, le_of_abs_le hk⟩
    have hex : ∃ k : ℕ, 0 < μ (Set.Icc (-(k : ℝ)) k) := by
      by_contra h
      push Not at h
      have h0 : ∀ k : ℕ, μ (Set.Icc (-(k : ℝ)) k) = 0 := fun k => nonpos_iff_eq_zero.mp (h k)
      have huniv0 : μ Set.univ = 0 := by
        rw [← hunion]
        exact measure_iUnion_null h0
      rw [measure_univ] at huniv0
      exact one_ne_zero huniv0
    obtain ⟨k, hk⟩ := hex
    have hint : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) μ := by
      refine Integrable.of_bound hcontInv.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [inv_le_one_iff₀]
      right
      nlinarith [sq_nonneg x]
    have hle : (1 + (k : ℝ) ^ 2)⁻¹ * μ.real (Set.Icc (-(k : ℝ)) k) ≤ ∫ x, (1 + x ^ 2)⁻¹ ∂μ := by
      have h1 : ∫ x in Set.Icc (-(k : ℝ)) k, (1 + (k : ℝ) ^ 2)⁻¹ ∂μ ≤
          ∫ x in Set.Icc (-(k : ℝ)) k, (1 + x ^ 2)⁻¹ ∂μ := by
        apply setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
        intro x hx
        apply inv_anti₀ (by positivity)
        have hsq : x ^ 2 ≤ (k : ℝ) ^ 2 := by
          nlinarith [hx.1, hx.2]
        linarith
      have h2 : ∫ x in Set.Icc (-(k : ℝ)) k, (1 + x ^ 2)⁻¹ ∂μ ≤ ∫ x, (1 + x ^ 2)⁻¹ ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => by positivity)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans h2
    have hreal_pos : 0 < μ.real (Set.Icc (-(k : ℝ)) k) :=
      ENNReal.toReal_pos hk.ne' (measure_ne_top μ _)
    have hprod_pos : 0 < (1 + (k : ℝ) ^ 2)⁻¹ * μ.real (Set.Icc (-(k : ℝ)) k) := by positivity
    linarith
  let K : ℝ := 2 / OMA.S_mo_37363.cost g f μ + 1
  have hK_pos : 0 < K := by positivity
  let ν : Measure ℝ := volume.restrict (Set.Icc K (K + 1))
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Real.volume_Icc]
  haveI : IsProbabilityMeasure ν := hν_prob
  have hν_ac : ν ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hν_bound : OMA.S_mo_37363.cost g f ν ≤ 2 * (1 + K ^ 2)⁻¹ := by
    rw [hcost_eq ν]
    have hle : ∫ x, (1 + x ^ 2)⁻¹ ∂ν ≤ ∫ _x, (1 + K ^ 2)⁻¹ ∂ν := by
      have hint : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) ν := by
        refine Integrable.of_bound hcontInv.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [inv_le_one_iff₀]
        right
        nlinarith [sq_nonneg x]
      apply integral_mono_ae hint (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      apply inv_anti₀ (by positivity)
      nlinarith [hx.1, hK_pos]
    rw [integral_const] at hle
    have hprob : ν.real Set.univ = 1 := by simp [Measure.real]
    rw [hprob, one_smul] at hle
    linarith
  have hlt : 2 * (1 + K ^ 2)⁻¹ < OMA.S_mo_37363.cost g f μ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + K ^ 2)]
    have h1 : 2 / OMA.S_mo_37363.cost g f μ < K := by dsimp [K]; linarith
    have h2 : 2 < K * OMA.S_mo_37363.cost g f μ := (div_lt_iff₀ hμ_pos).mp h1
    have h3 : K ≤ K ^ 2 := by nlinarith [show 1 ≤ K by dsimp [K]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hμ_pos]]
    nlinarith
  linarith [hμ_min ν hν_prob hν_ac]
