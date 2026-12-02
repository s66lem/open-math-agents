import OMAStatements.S_mo_157451
import Mathlib

open MeasureTheory Set OMA.S_mo_157451

theorem OMA.solution : type_of% @OMA.S_mo_157451.main := by
  intro X _ μ σ _ _ u q hflow ⟨a, ha_pos, S, hS_meas, hS_pos, hS_lb⟩ ⟨C, c, hC_pos, hc_pos, hdecay⟩
  rcases hflow with ⟨hu_nn, hq_nn, hu_meas, htest⟩
  have hS_le : μ.real S ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ S)
  let K : ℝ := σ.real Set.univ * C / (2 * c)
  let E : ℝ := (K + μ.real Set.univ * Real.log 2 - μ.real S * Real.log a + 1) / μ.real S
  let δ : ℝ := Real.exp (-E)
  have hδ_pos : 0 < δ := Real.exp_pos (-E)
  let F : ℝ → ℝ := fun r => Real.log (r + δ)
  let G : ℝ → ℝ := fun r => (r + δ)⁻¹
  let H : ℝ → ℝ := fun r => -((r + δ) ^ 2)⁻¹
  have hFGH : ∀ r ≥ 0, HasDerivAt F (G r) r ∧ HasDerivAt G (H r) r := by
    intro r hr
    have hrδ : r + δ ≠ 0 := ne_of_gt (by linarith)
    constructor
    · have h1 : HasDerivAt (fun s => s + δ) 1 r := (hasDerivAt_id r).add_const δ
      have h2 := h1.log hrδ
      simpa [F, G] using h2
    · have h1 : HasDerivAt (fun s => s + δ) 1 r := (hasDerivAt_id r).add_const δ
      have h2 := h1.inv hrδ
      apply h2.congr_deriv
      simp [H, div_eq_mul_inv]
  rcases htest F G H hFGH with ⟨hcont, hderiv⟩
  let M : ℝ → ℝ := fun t => (∫ x, F (u t x) ∂μ) - K * Real.exp (-c * t)
  have hM_cont : ContinuousOn M (Ici 0) := by
    refine hcont.sub ?_
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hM_deriv : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivAt M
      (-(1 / 2 : ℝ) * ((∫ x, H (u t x) * q t x ∂μ) + ∫ x, G (u t x) * (u t x) ^ 2 ∂σ) +
        (1 / 2 : ℝ) * (σ.real Set.univ * (C * Real.exp (-c * t)))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have h1 := hderiv t ht
    have h2 : HasDerivAt (fun s => K * Real.exp (-c * s))
        (K * (Real.exp (-c * t) * (-c))) t := by
      have ha : HasDerivAt (fun s => -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact (ha.exp).const_mul K
    have hsub := h1.sub h2
    have heq : -(K * (Real.exp (-c * t) * -c)) =
        (1 / 2 : ℝ) * (σ.real Set.univ * (C * Real.exp (-c * t))) := by
      dsimp [K]
      field_simp [ne_of_gt hc_pos] <;> ring
    apply hsub.congr_deriv
    rw [sub_eq_add_neg, heq]
  have hM_mono : MonotoneOn M (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hM_cont ?_ ?_
    · intro t ht
      exact (hM_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hM_deriv t ht).deriv]
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      have hH_nonpos : (∫ x, H (u t x) * q t x ∂μ) ≤ 0 := by
        refine integral_nonpos fun x => ?_
        have h1 : H (u t x) ≤ 0 := by
          dsimp [H]
          exact neg_nonpos.2 (inv_nonneg.2 (sq_nonneg _))
        exact mul_nonpos_of_nonpos_of_nonneg h1 (hq_nn t ht0 x)
      have hG_le : (∫ x, G (u t x) * (u t x) ^ 2 ∂σ) ≤
          σ.real Set.univ * (C * Real.exp (-c * t)) := by
        have hbd : ∀ x, G (u t x) * (u t x) ^ 2 ≤ C * Real.exp (-c * t) := by
          intro x
          have hux_nn : 0 ≤ u t x := hu_nn t ht0 x
          have hux_le : u t x ≤ C * Real.exp (-c * t) := hdecay t ht0 x
          have hdenom : 0 < u t x + δ := by linarith
          have h1 : G (u t x) * (u t x) ^ 2 ≤ u t x := by
            dsimp [G]
            rw [inv_mul_eq_div, div_le_iff₀ hdenom]
            nlinarith
          exact le_trans h1 hux_le
        have hint : Integrable (fun x => G (u t x) * (u t x) ^ 2) σ := by
          refine Integrable.mono' (integrable_const (C * Real.exp (-c * t))) ?_ ?_
          · have hmeas_G : Measurable (fun x => G (u t x) * (u t x) ^ 2) :=
              (((hu_meas t ht0).add_const δ).inv).mul ((hu_meas t ht0).pow_const 2)
            exact hmeas_G.aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun x => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (by linarith [hu_nn t ht0 x])) (sq_nonneg _))]
            exact hbd x
        calc (∫ x, G (u t x) * (u t x) ^ 2 ∂σ)
            ≤ ∫ _x, (C * Real.exp (-c * t)) ∂σ := integral_mono hint (integrable_const _) hbd
          _ = σ.real Set.univ * (C * Real.exp (-c * t)) := by
              rw [integral_const, smul_eq_mul]
      linarith
  let T : ℝ := max 0 (Real.log (C / δ) / c)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hM_le : M 0 ≤ M T := hM_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT_nn) hT_nn
  have hCT_le : C * Real.exp (-c * T) ≤ δ := by
    have hT_ge : Real.log (C / δ) / c ≤ T := le_max_right _ _
    have hmul : Real.log (C / δ) ≤ c * T := by simpa only [mul_comm] using (div_le_iff₀ hc_pos).1 hT_ge
    have hexp : Real.exp (-c * T) ≤ δ / C := by
      have h1 : -(c * T) ≤ -Real.log (C / δ) := by linarith
      calc Real.exp (-c * T) = Real.exp (-(c * T)) := by ring_nf
        _ ≤ Real.exp (-Real.log (C / δ)) := Real.exp_le_exp.2 h1
        _ = (Real.exp (Real.log (C / δ)))⁻¹ := Real.exp_neg _
        _ = (C / δ)⁻¹ := by rw [Real.exp_log (div_pos hC_pos hδ_pos)]
        _ = δ / C := inv_div C δ
    calc C * Real.exp (-c * T) ≤ C * (δ / C) := mul_le_mul_of_nonneg_left hexp (le_of_lt hC_pos)
      _ = δ := by field_simp [ne_of_gt hC_pos]
  have hint_F : ∀ t ≥ 0, Integrable (fun x => F (u t x)) μ := by
    intro t ht0
    let B : ℝ := max |Real.log δ| |Real.log (C * Real.exp (-c * t) + δ)|
    refine Integrable.mono' (integrable_const B) ?_ ?_
    · exact ((hu_meas t ht0).add_const δ).log.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      have h1 : Real.log δ ≤ F (u t x) := Real.log_le_log hδ_pos (by linarith [hu_nn t ht0 x])
      have h2 : F (u t x) ≤ Real.log (C * Real.exp (-c * t) + δ) :=
        Real.log_le_log (by linarith [hu_nn t ht0 x]) (by linarith [hdecay t ht0 x])
      have habs : |F (u t x)| ≤ B := by
        rw [abs_le]
        constructor
        · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1)
        · exact le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))
      exact habs
  have hupper : (∫ x, F (u T x) ∂μ) ≤ μ.real Set.univ * Real.log (2 * δ) := by
    calc (∫ x, F (u T x) ∂μ)
        ≤ ∫ _x, Real.log (2 * δ) ∂μ := by
          refine integral_mono (hint_F T hT_nn) (integrable_const _) fun x => ?_
          exact Real.log_le_log (by linarith [hu_nn T hT_nn x]) (by linarith [hdecay T hT_nn x])
      _ = μ.real Set.univ * Real.log (2 * δ) := by rw [integral_const, smul_eq_mul]
  have hlower : μ.real S * Real.log a + μ.real Sᶜ * Real.log δ ≤ ∫ x, F (u 0 x) ∂μ := by
    have hsplit : (∫ x, F (u 0 x) ∂μ) = (∫ x in S, F (u 0 x) ∂μ) + ∫ x in Sᶜ, F (u 0 x) ∂μ :=
      (integral_add_compl hS_meas (hint_F 0 le_rfl)).symm
    rw [hsplit]
    have h1 : μ.real S * Real.log a ≤ ∫ x in S, F (u 0 x) ∂μ := by
      calc μ.real S * Real.log a = ∫ _x in S, Real.log a ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in S, F (u 0 x) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ S))
              (hint_F 0 le_rfl).integrableOn hS_meas fun x hx => ?_
            exact Real.log_le_log ha_pos (by linarith [hS_lb x hx])
    have h2 : μ.real Sᶜ * Real.log δ ≤ ∫ x in Sᶜ, F (u 0 x) ∂μ := by
      calc μ.real Sᶜ * Real.log δ = ∫ _x in Sᶜ, Real.log δ ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in Sᶜ, F (u 0 x) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Sᶜ))
              (hint_F 0 le_rfl).integrableOn hS_meas.compl fun x _ => ?_
            exact Real.log_le_log hδ_pos (by linarith [hu_nn 0 le_rfl x])
    linarith
  have hK_nn : 0 ≤ K * Real.exp (-c * T) := by
    dsimp [K]
    exact mul_nonneg (div_nonneg (mul_nonneg measureReal_nonneg (le_of_lt hC_pos)) (by linarith))
      (le_of_lt (Real.exp_pos _))
  have hMT_le : M T ≤ μ.real Set.univ * Real.log (2 * δ) := by
    dsimp [M]; linarith
  have hM0_ge : μ.real S * Real.log a + μ.real Sᶜ * Real.log δ - K ≤ M 0 := by
    dsimp [M]
    simp only [mul_zero, Real.exp_zero, mul_one]
    linarith
  have hmeas_sum : μ.real S + μ.real Sᶜ = μ.real Set.univ := by
    rw [← measureReal_union disjoint_compl_right hS_meas.compl, Set.union_compl_self]
  have hlog2δ : Real.log (2 * δ) = Real.log 2 + Real.log δ :=
    Real.log_mul (by norm_num) (ne_of_gt hδ_pos)
  have hlogδ : Real.log δ = -E := Real.log_exp (-E)
  have hE_eq : μ.real S * E = K + μ.real Set.univ * Real.log 2 - μ.real S * Real.log a + 1 := by
    dsimp [E]
    field_simp [ne_of_gt hS_pos]
  rw [hlog2δ] at hMT_le
  have hcomb : μ.real S * Real.log a + μ.real Sᶜ * Real.log δ - K ≤
      (μ.real S + μ.real Sᶜ) * (Real.log 2 + Real.log δ) := by
    rw [hmeas_sum]
    linarith
  rw [hlogδ] at hcomb
  rw [← hmeas_sum, add_mul] at hE_eq
  linarith [show (0 : ℝ) < 1 by norm_num]
