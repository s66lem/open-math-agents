import OMAStatements.S_mo_390972

open OMA.S_mo_390972 Filter TopologicalSpace Topology

private lemma complementIndicator_injective {X : Type*} [MetricSpace X] :
    Function.Injective (complementIndicator (X := X)) := by
  intro K₁ K₂ h
  ext x
  have hx := congrArg (fun f : C(X, Prop) => f x) h
  dsimp only [complementIndicator, ContinuousMap.coe_mk] at hx
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_390972.main := by
  intro X _
  classical
  let instEM : PseudoEMetricSpace (Compacts X) :=
    { edist := fun K L => Metric.hausdorffEDist (K : Set X) (L : Set X)
      edist_self := fun K => Metric.hausdorffEDist_self
      edist_comm := fun K L => Metric.hausdorffEDist_comm
      edist_triangle := fun K L M => Metric.hausdorffEDist_triangle }
  let ret : C(X, Prop) → Compacts X :=
    Function.invFun (complementIndicator (X := X))
  have hret : ∀ K : Compacts X, ret (complementIndicator K) = K :=
    Function.leftInverse_invFun complementIndicator_injective
  refine ⟨TopologicalSpace.induced ret instEM.toUniformSpace.toTopologicalSpace, ?_⟩
  intro K L
  let τ := instEM.toUniformSpace.toTopologicalSpace
  rw [@nhds_induced _ _ τ ret, Filter.tendsto_comap_iff]
  have hcomp : ret ∘ (fun n => complementIndicator (K n)) = K := by
    funext n
    exact hret (K n)
  rw [hcomp, hret L]
  letI : PseudoEMetricSpace (Compacts X) := instEM
  change Tendsto K atTop (@nhds _ τ L) ↔ _
  constructor
  · intro h
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    exact (EMetric.tendsto_nhds.1 h ε hε).mono fun _ hdist => hdist.le
  · intro h
    apply EMetric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    exact (ENNReal.tendsto_nhds_zero.1 h δ hδ).mono fun _ hdist => hdist.trans_lt hδε
