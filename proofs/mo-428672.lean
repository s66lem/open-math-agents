import OMAStatements.S_mo_428672

open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_428672.main := by
  intro d Ω k u hΩ hk_nn hk_m _ hu_m hk_sym _ hu_out _ hint
  let S : Set (Fin d → ℝ) := Ω + OMA.S_mo_428672.essSupp k
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    rcases Set.mem_add.mp hz with ⟨x, hx, s, hs, rfl⟩
    refine ⟨(fun w => w + s) '' Ω, ?_, ?_, ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact Set.add_mem_add hw hs
    · have hpre : (fun w => w + s) '' Ω = (fun w => w - s) ⁻¹' Ω := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          simpa only [Set.mem_preimage, add_sub_cancel_right] using hz
        · intro hw
          exact ⟨w - s, hw, sub_add_cancel w s⟩
      rw [hpre]
      exact hΩ.preimage (continuous_id.sub continuous_const)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have hmeas_prod :
      Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ENNReal.ofReal (|u p.2| ^ 2 * k (p.1 - p.2))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((hu_m.comp measurable_snd).abs.pow_const 2).mul ?_
    exact hk_m.comp (measurable_fst.sub measurable_snd)
  have hswap :
      (∫⁻ y in S, ∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) = 0 := by
    rw [← hint]
    exact (MeasureTheory.lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
  have hinner_meas :
      Measurable (fun y : Fin d → ℝ => ∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) :=
    hmeas_prod.lintegral_prod_left'
  have hae_zero :
      ∀ᵐ y ∂(volume.restrict S),
        (∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) = 0 :=
    (MeasureTheory.lintegral_eq_zero_iff hinner_meas).mp hswap
  have hu_in_S : u =ᵐ[volume.restrict S] 0 := by
    have hae_mem : ∀ᵐ y ∂(volume.restrict S), y ∈ S := ae_restrict_mem hS_meas
    filter_upwards [hae_zero, hae_mem] with y hy hyS
    by_contra huy
    have huy_pos : 0 < |u y| ^ 2 := pow_pos (abs_pos.mpr huy) 2
    rcases Set.mem_add.mp hyS with ⟨x₀, hx₀, s, hs, rfl⟩
    have hkx_meas : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (|u (x₀ + s)| ^ 2 * k (x - (x₀ + s)))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (hk_m.comp (measurable_id.sub measurable_const)))
    have hae_x :
        ∀ᵐ x ∂(volume.restrict Ω), ENNReal.ofReal (|u (x₀ + s)| ^ 2 * k (x - (x₀ + s))) = 0 :=
      (MeasureTheory.lintegral_eq_zero_iff hkx_meas).mp hy
    have hae_kΩ : ∀ᵐ x ∂(volume.restrict Ω), k (x - (x₀ + s)) = 0 := by
      filter_upwards [hae_x] with x hx
      have hle : |u (x₀ + s)| ^ 2 * k (x - (x₀ + s)) ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
      have hge : 0 ≤ |u (x₀ + s)| ^ 2 * k (x - (x₀ + s)) :=
        mul_nonneg huy_pos.le (hk_nn _)
      have hzero : |u (x₀ + s)| ^ 2 * k (x - (x₀ + s)) = 0 := le_antisymm hle hge
      exact (mul_eq_zero.mp hzero).resolve_left huy_pos.ne'
    let O : Set (Fin d → ℝ) := (fun z => (x₀ + s) - z) ⁻¹' Ω
    have hO_open : IsOpen O := hΩ.preimage (continuous_const.sub continuous_id)
    have hsO : s ∈ O := by
      show (x₀ + s) - s ∈ Ω
      simpa using hx₀
    have hmp : MeasurePreserving (fun z : Fin d → ℝ => (x₀ + s) - z) volume volume :=
      Measure.measurePreserving_sub_left volume (x₀ + s)
    have hae_kO : k =ᵐ[volume.restrict O] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hO_open.measurableSet]
      have hae_Ω' : ∀ᵐ x ∂volume, x ∈ Ω → k (x - (x₀ + s)) = 0 :=
        (ae_restrict_iff' hΩ_meas).mp hae_kΩ
      have hpull := hmp.quasiMeasurePreserving.ae hae_Ω'
      filter_upwards [hpull] with z hz hzO
      have h0 := hz hzO
      have hneg : (x₀ + s) - z - (x₀ + s) = -z := by abel
      rw [hneg, ← hk_sym] at h0
      exact h0
    have hnot : s ∉ OMA.S_mo_428672.essSupp k := by
      simp only [OMA.S_mo_428672.essSupp, Set.mem_compl_iff, not_not, Set.mem_sUnion,
        Set.mem_ofPred_eq]
      exact ⟨O, ⟨hO_open, hae_kO⟩, hsO⟩
    exact hnot hs
  have h1 : ∀ᵐ y ∂volume, y ∈ S → u y = 0 := (ae_restrict_iff' hS_meas).mp hu_in_S
  have h2 : ∀ᵐ y ∂volume, y ∈ Sᶜ → u y = 0 := (ae_restrict_iff' hS_meas.compl).mp hu_out
  filter_upwards [h1, h2] with y hy1 hy2
  by_cases hyS : y ∈ S
  · exact hy1 hyS
  · exact hy2 hyS
