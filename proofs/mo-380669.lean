import OMAStatements.S_mo_380669
import Mathlib

open OMA.S_mo_380669

open MvPolynomial

private lemma b14Conormal (k : Type*) [Field k] {n : ℕ} (r : Coordinates k n)
    (hr : project k n r = 0) : conormalInjective k (hypersurfaceMap k r hr) := by
  let A := Coordinates k n ⧸ Ideal.span {r}
  let S := Base k n
  let p : A →ₐ[k] S := hypersurfaceMap k r hr
  let s : S →ₐ[k] A := (Ideal.Quotient.mkₐ k (Ideal.span {r})).comp (MvPolynomial.rename Sum.inl)
  have hs : p.comp s = AlgHom.id k S := by
    apply MvPolynomial.algHom_ext
    intro i
    change p (Ideal.Quotient.mkₐ k (Ideal.span {r}) (rename Sum.inl (X i))) = X i
    rw [rename_X]
    change (project k n) (X (Sum.inl i)) = X i
    simp [project]
  letI : Algebra A S := p.toRingHom.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom p
  change Function.Injective (KaehlerDifferential.kerCotangentToTensor k A S)
  have hp : Function.Surjective (algebraMap A S) := fun x => ⟨s x, DFunLike.congr_fun hs x⟩
  have heq : IsScalarTower.toAlgHom k A S = p := rfl
  have ht : ∃ g, (IsScalarTower.toAlgHom k A S).kerSquareLift.comp g = AlgHom.id k S := by
    rw [heq]
    refine ⟨(Ideal.Quotient.mkₐ k _).comp s, ?_⟩
    apply AlgHom.ext
    intro x
    change p.kerSquareLift (Ideal.Quotient.mk _ (s x)) = x
    rw [AlgHom.kerSquareLift_mk]
    exact DFunLike.congr_fun hs x
  obtain ⟨t, ht⟩ := ht
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hp).symm ⟨t, ht⟩
  exact Function.LeftInverse.injective (fun x => DFunLike.congr_fun hl x)

theorem OMA.solution : type_of% @OMA.S_mo_380669.main := by
  intro k _
  exact ⟨b14Conormal k (node k) (by simp [node, project, killed, retained]),
    b14Conormal k (quadric k) (by simp [quadric, project, killed, retained])⟩
