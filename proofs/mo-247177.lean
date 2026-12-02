import OMAStatements.S_mo_247177
import Mathlib

open OMA.S_mo_247177
open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247177.main) := by
  classical
  intro h
  let C := {s : Finset (Fin 2) // s.card ≤ 1}
  have hC : Skeletal C := by
    rintro x y ⟨e⟩
    exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)
  have hD : Skeletal Cᵒᵖ := by
    rintro x y ⟨e⟩
    exact Opposite.unop_injective (hC ⟨e.unop.symm⟩)
  have hcount (m : ℕ) : chainCount C m = chainCount Cᵒᵖ m := by
    let e := ComposableArrows.opEquivalence C m
    let f : ComposableArrows C m ≃ ComposableArrows Cᵒᵖ m :=
      { toFun := fun x => e.functor.obj (Opposite.op x)
        invFun := fun y => (e.inverse.obj y).unop
        left_inv := fun x =>
          (functor_skeletal hC) ⟨(e.unitIso.app (Opposite.op x)).unop⟩
        right_inv := fun y => (functor_skeletal hD) ⟨e.counitIso.app y⟩ }
    exact Nat.card_congr f
  have hz : zeta C = zeta Cᵒᵖ := by simp only [zeta, hcount]
  obtain ⟨e⟩ := h C Cᵒᵖ hz
  let b : C := ⟨∅, by simp⟩
  let t : C := (e.functor.obj b).unop
  have ht (x : C) : x ≤ t := by
    have hb : b ≤ e.inverse.obj (Opposite.op x) := Finset.empty_subset _
    exact leOfHom ((e.functor.map (homOfLE hb)) ≫
      e.counitIso.hom.app (Opposite.op x)).unop
  have both : ({0, 1} : Finset (Fin 2)) ⊆ t.val := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h1
    · exact ht (⟨{0}, by simp⟩ : C) (Finset.mem_singleton_self _)
    · have heq := Finset.mem_singleton.mp h1
      subst i
      exact ht (⟨{1}, by simp⟩ : C) (Finset.mem_singleton_self _)
  have hcard := Finset.card_le_card both
  have htwo : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have htcard : t.val.card ≤ 1 := t.property
  omega
