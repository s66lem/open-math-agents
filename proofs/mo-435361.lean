import OMAStatements.S_mo_435361

open Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_435361.main := by
  intro C hCmeas hCbdd p _
  have hC_lt : volume C < ⊤ := hCbdd.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict C) := ⟨by simp [hC_lt]⟩
  have hint_cont : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f C volume := by
    intro f hf
    have hcomp : IsCompact (closure C) := hCbdd.isCompact_closure
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hCmeas] with x hx
    exact hM x (subset_closure hx)
  have h1 : IntegrableOn (fun x : ℝ × ℝ => (x.2 - p.2) ^ 2) C volume :=
    hint_cont _ ((continuous_snd.sub continuous_const).pow 2)
  have h2 : IntegrableOn (fun x : ℝ × ℝ => (x.1 - p.1) ^ 2) C volume :=
    hint_cont _ ((continuous_fst.sub continuous_const).pow 2)
  have h12 : IntegrableOn (fun x : ℝ × ℝ => (x.2 - p.2) * (x.1 - p.1)) C volume :=
    hint_cont _ ((continuous_snd.sub continuous_const).mul (continuous_fst.sub continuous_const))
  let A : ℝ := ∫ x in C, (x.2 - p.2) ^ 2
  let B : ℝ := ∫ x in C, (x.1 - p.1) ^ 2
  let D : ℝ := ∫ x in C, (x.2 - p.2) * (x.1 - p.1)
  let F : ℝ → ℝ := fun θ => ∫ x in C, ((x.2 - p.2) * cos θ - (x.1 - p.1) * sin θ) ^ 2
  have hF_eq : ∀ θ : ℝ, F θ = A * cos θ ^ 2 - 2 * D * (cos θ * sin θ) + B * sin θ ^ 2 := by
    intro θ
    dsimp [F, A, B, D]
    let f₁ : ℝ × ℝ → ℝ := fun x => cos θ ^ 2 * (x.2 - p.2) ^ 2
    let f₂ : ℝ × ℝ → ℝ := fun x => 2 * (cos θ * sin θ) * ((x.2 - p.2) * (x.1 - p.1))
    let f₃ : ℝ × ℝ → ℝ := fun x => sin θ ^ 2 * (x.1 - p.1) ^ 2
    have hf₁ : Integrable f₁ (volume.restrict C) := h1.const_mul _
    have hf₂ : Integrable f₂ (volume.restrict C) := h12.const_mul _
    have hf₃ : Integrable f₃ (volume.restrict C) := h2.const_mul _
    have hpt : (fun x : ℝ × ℝ => ((x.2 - p.2) * cos θ - (x.1 - p.1) * sin θ) ^ 2) =
        (f₁ - f₂) + f₃ := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, f₁, f₂, f₃]
      ring
    rw [hpt]
    change (∫ x in C, (f₁ - f₂) x + f₃ x) = _
    rw [integral_add (hf₁.sub hf₂) hf₃]
    change (∫ x in C, f₁ x - f₂ x) + _ = _
    rw [integral_sub hf₁ hf₂]
    simp only [f₁, f₂, f₃, integral_const_mul]
    ring
  let g : ℝ → ℝ := fun θ => F θ - F (θ + π / 2)
  have hg_cont : Continuous g := by
    have hF_cont : Continuous F := by
      have : F = fun θ => A * cos θ ^ 2 - 2 * D * (cos θ * sin θ) + B * sin θ ^ 2 := funext hF_eq
      rw [this]
      fun_prop
    exact hF_cont.sub (hF_cont.comp (continuous_id.add continuous_const))
  have hF_pi : F π = F 0 := by
    rw [hF_eq π, hF_eq 0, cos_pi, sin_pi, cos_zero, sin_zero]
    ring
  have hg_half : g (π / 2) = -g 0 := by
    dsimp [g]
    have : π / 2 + π / 2 = π := by ring
    rw [this, hF_pi, zero_add]
    ring
  have h0pi : (0 : ℝ) ≤ π / 2 := by positivity
  rcases le_or_gt (g 0) 0 with hle | hgt
  · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g (π / 2)) := ⟨hle, by linarith⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc h0pi hg_cont.continuousOn hmem
    exact ⟨θ, sub_eq_zero.mp hθ⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (g (π / 2)) (g 0) := ⟨by linarith, hgt.le⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' h0pi hg_cont.continuousOn hmem
    exact ⟨θ, sub_eq_zero.mp hθ⟩
