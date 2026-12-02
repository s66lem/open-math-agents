import OMAStatements.S_mo_460936
open OMA.S_mo_460936

open Filter Set TopologicalSpace
open scoped Topology

private lemma uniformContinuous_constantFunctions (Z : Type) :
    UniformContinuous (fun c : ℂ => UniformFun.ofFun (fun _ : Z => c)) := by
  rw [UniformContinuous, (UniformFun.hasBasis_uniformity Z ℂ).tendsto_right_iff]
  intro V hV
  filter_upwards [hV] with p hp z using hp

private noncomputable def constantStage (a b : ℝ) (c : ℂ) : Stage a b 1 where
  f := fun _ => c
  series := PowerSeries.C c
  holo := differentiableOn_const c
  asymptotic := by
    intro n w
    cases n with
    | zero =>
      exact ⟨‖c‖, by simp [remainder]⟩
    | succ n =>
      exact ⟨0, by simp [remainder, PowerSeries.trunc_C]⟩

theorem OMA.solution : type_of% @OMA.S_mo_460936.main := by
  intro a b _ _ h
  let I : Ideal (PowerSeries ℂ) := Ideal.span {PowerSeries.X}
  letI : TopologicalSpace (PowerSeries ℂ) := I.adicTopology
  letI : TopologicalSpace (SectorGerm a b) := germTopology a b
  letI : TopologicalSpace (Stage a b 1) := stageTopology a b 1
  have hs : Continuous (constantStage a b) := by
    change @Continuous ℂ (Stage a b 1) _ (stageTopology a b 1) (constantStage a b)
    unfold stageTopology
    apply continuous_iInf_rng.mpr
    intro n
    apply continuous_iInf_rng.mpr
    intro w
    apply continuous_induced_rng.mpr
    cases n with
    | zero =>
      simpa [Function.comp_def, constantStage, remainder] using
        (uniformContinuous_constantFunctions w.points).continuous
    | succ n =>
      simpa [Function.comp_def, constantStage, remainder, PowerSeries.trunc_C] using
        (continuous_const : Continuous (fun _ : ℂ => UniformFun.ofFun (fun _ : w.points => (0 : ℂ))))
  have hr : (0 : ℝ) < 1 := zero_lt_one
  have hg : Continuous (toGerm (a := a) (b := b) hr) := by
    apply continuous_le_rng _ continuous_coinduced_rng
    change TopologicalSpace.coinduced (toGerm hr) (stageTopology a b 1) ≤ germTopology a b
    unfold germTopology
    exact le_iSup_of_le 1 (le_iSup_of_le hr le_rfl)
  have hc : Continuous (PowerSeries.C : ℂ → PowerSeries ℂ) := by
    change Continuous (taylor ∘ (toGerm hr ∘ constantStage a b))
    exact h.comp (hg.comp hs)
  have hi : (I : Set (PowerSeries ℂ)) ∈ nhds (0 : PowerSeries ℂ) :=
    I.hasBasis_nhds_zero_adic.mem_iff.mpr ⟨1, trivial, by simp⟩
  have hm : PowerSeries.C ⁻¹' (I : Set (PowerSeries ℂ)) ∈ nhds (0 : ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hi)
  have hset : PowerSeries.C ⁻¹' (I : Set (PowerSeries ℂ)) = ({0} : Set ℂ) := by
    ext c
    simp [I, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  rw [hset] at hm
  apply not_isOpen_singleton (0 : ℂ)
  exact isOpen_iff_mem_nhds.mpr (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hm)
