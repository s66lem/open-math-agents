import OMAStatements.S_mo_442121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  intro K _ A _ _ _ _
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  let q (I : MaximalSpectrum A) := Ideal.Quotient.mkₐ K I.asIdeal
  letI (I : MaximalSpectrum A) : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  let F (e : A ≃ₐ[K] A) : ∀ I : MaximalSpectrum A, A →ₐ[K] A ⧸ I.asIdeal :=
    fun I => (q I).comp e.toAlgHom
  apply Finite.of_injective F
  intro e f h
  apply AlgEquiv.ext
  intro a
  apply (IsArtinianRing.equivPi A).injective
  funext I
  exact congrArg (fun g : ∀ I : MaximalSpectrum A, A →ₐ[K] A ⧸ I.asIdeal => g I a) h
