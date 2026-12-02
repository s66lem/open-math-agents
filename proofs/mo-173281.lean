import OMAStatements.S_mo_173281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  constructor
  · intro G _ u v
    simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
    group
  · let u : FreeGroup Bool := FreeGroup.of false
    let v : FreeGroup Bool := FreeGroup.of true
    refine ⟨MulAut.conj u, MulAut.conj u, u, v, u * v, Commute.refl _, ?_, ?_⟩
    · simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
      group
    ·
      intro hcomm
      let φ : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
        FreeGroup.lift (fun b => if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2)
      have hEq : φ (u * v) = φ (v * u) := congrArg φ hcomm
      have hval := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hEq
      simp only [map_mul, φ, u, v, FreeGroup.lift.of, Equiv.Perm.mul_apply] at hval
      exact absurd hval (by decide)
