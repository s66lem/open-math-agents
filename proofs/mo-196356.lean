import OMAStatements.S_mo_196356

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ _ _ _ X Y _ _ hXne hYne
  have hXnonneg : 0 ≤ OMA.S_mo_196356.orliczNorm μ (fun x => (ψ x : EReal)) X :=
    Real.sInf_nonneg (fun c hc => le_of_lt hc.1)
  have hYnonneg : 0 ≤ OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y :=
    Real.sInf_nonneg (fun c hc => le_of_lt hc.1)
  by_cases hIntXY : Integrable (fun ω => X ω * Y ω) μ
  · have hpair : ∀ c₁ c₂ : ℝ,
        OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c₁ →
        OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c₂ →
        ∫ ω, X ω * Y ω ∂μ ≤ 2 * c₁ * c₂ := by
      intro c₁ c₂ hc₁ hc₂
      have hc₁pos : 0 < c₁ := hc₁.1
      have hc₂pos : 0 < c₂ := hc₂.1
      have hIntL : Integrable (fun ω => (X ω / c₁) * (Y ω / c₂)) μ := by
        have : (fun ω => (X ω / c₁) * (Y ω / c₂)) = fun ω => (X ω * Y ω) * (c₁ * c₂)⁻¹ := by
          ext ω; ring
        rw [this]
        exact hIntXY.mul_const _
      have hIntR : Integrable
          (fun ω => ((ψ (X ω / c₁) : EReal)).toReal + (OMA.S_mo_196356.conj ψ (Y ω / c₂)).toReal) μ :=
        hc₁.2.2.1.add hc₂.2.2.1
      have hmono : ∫ ω, (X ω / c₁) * (Y ω / c₂) ∂μ ≤
          ∫ ω, (((ψ (X ω / c₁) : EReal)).toReal + (OMA.S_mo_196356.conj ψ (Y ω / c₂)).toReal) ∂μ := by
        apply integral_mono_ae hIntL hIntR
        filter_upwards [hc₂.2.1] with ω hω
        have hle : (((X ω / c₁) * (Y ω / c₂) - ψ (X ω / c₁) : ℝ) : EReal) ≤
            OMA.S_mo_196356.conj ψ (Y ω / c₂) :=
          le_iSup (fun x : ℝ => ((x * (Y ω / c₂) - ψ x : ℝ) : EReal)) (X ω / c₁)
        have hreal : (X ω / c₁) * (Y ω / c₂) - ψ (X ω / c₁) ≤
            (OMA.S_mo_196356.conj ψ (Y ω / c₂)).toReal := by
          have := EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) hω
          simpa only [EReal.toReal_coe] using this
        simp only [EReal.toReal_coe]
        linarith
      rw [integral_add hc₁.2.2.1 hc₂.2.2.1] at hmono
      have hsum2 : (∫ ω, ((ψ (X ω / c₁) : EReal)).toReal ∂μ) +
          (∫ ω, (OMA.S_mo_196356.conj ψ (Y ω / c₂)).toReal ∂μ) ≤ 2 := by
        linarith [hc₁.2.2.2, hc₂.2.2.2]
      have hdiv : (∫ ω, X ω * Y ω ∂μ) / (c₁ * c₂) ≤ 2 := by
        have heq : (∫ ω, (X ω / c₁) * (Y ω / c₂) ∂μ) = (∫ ω, X ω * Y ω ∂μ) / (c₁ * c₂) := by
          have : (fun ω => (X ω / c₁) * (Y ω / c₂)) = fun ω => (X ω * Y ω) / (c₁ * c₂) := by
            ext ω; ring
          rw [this, integral_div]
        linarith
      rw [div_le_iff₀ (mul_pos hc₁pos hc₂pos)] at hdiv
      linarith
    have hYstep : ∀ c₁ : ℝ,
        OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c₁ →
        ∫ ω, X ω * Y ω ∂μ ≤ 2 * c₁ * OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y := by
      intro c₁ hc₁
      have h2c₁ : 0 < 2 * c₁ := by linarith [hc₁.1]
      have hle : (∫ ω, X ω * Y ω ∂μ) / (2 * c₁) ≤
          OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y := by
        apply le_csInf hYne
        intro c₂ hc₂
        rw [div_le_iff₀ h2c₁]
        linarith [hpair c₁ c₂ hc₁ hc₂]
      rw [div_le_iff₀ h2c₁] at hle
      linarith
    by_cases hY0 : OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y = 0
    · obtain ⟨c₁, hc₁⟩ := hXne
      have := hYstep c₁ hc₁
      rw [hY0] at this ⊢
      linarith
    · have hYpos : 0 < OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y :=
        lt_of_le_of_ne hYnonneg (Ne.symm hY0)
      have h2Y : 0 < 2 * OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y := by positivity
      have hle : (∫ ω, X ω * Y ω ∂μ) /
          (2 * OMA.S_mo_196356.orliczNorm μ (OMA.S_mo_196356.conj ψ) Y) ≤
          OMA.S_mo_196356.orliczNorm μ (fun x => (ψ x : EReal)) X := by
        apply le_csInf hXne
        intro c₁ hc₁
        rw [div_le_iff₀ h2Y]
        linarith [hYstep c₁ hc₁]
      rw [div_le_iff₀ h2Y] at hle
      linarith
  · rw [integral_undef hIntXY]
    positivity
