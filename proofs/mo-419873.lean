import OMAStatements.S_mo_419873
import Mathlib

open CategoryTheory CategoryTheory.PreGaloisCategory in
theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  constructor
  · intro C D _ _ _ _ F G _ _ e h
    let E : (D ⥤ FintypeCat) ≌ (C ⥤ FintypeCat) := e.congrLeft.symm
    let a : Aut G ≃* Aut F :=
      (E.fullyFaithfulFunctor.autMulEquivOfFullyFaithful G).trans (Aut.autMulEquivOfIso h)
    have hc : Continuous a := by
      rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding F).isInducing,
        continuous_pi_iff]
      intro X
      change Continuous ((fun u : Aut (G.obj (e.functor.obj X)) =>
        Aut.autMulEquivOfIso (h.app X) u) ∘ (fun u => autEmbedding G u (e.functor.obj X)))
      exact continuous_of_discreteTopology.comp ((continuous_apply _).comp continuous_induced_dom)
    exact ⟨{ a with
      continuous_toFun := hc
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv) hc }⟩
  · infer_instance
