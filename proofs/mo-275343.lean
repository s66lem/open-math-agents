import OMAStatements.S_mo_275343
import Mathlib

open OMA.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map f
  let v : Fin n → ZMod 2 := fun _ => 1
  have hvB : Matrix.vecMul v B = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, v, one_mul, Pi.zero_apply, B, Matrix.map_apply, f,
      Int.coe_castRingHom]
    rw [← Int.cast_sum]
    obtain ⟨k, hk⟩ := hA j
    rw [hk, ← two_mul]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have h0 : Matrix.vecMul v (B * B.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvB, Matrix.zero_vecMul]
  have hdet0 : B.det = 0 := by
    have h := congr_fun h0 ⟨0, hn⟩
    simp only [Matrix.mul_adjugate, Matrix.vecMul, dotProduct, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, v, one_mul, Pi.zero_apply] at h
    exact h
  have hdet : (A.det : ZMod 2) = 0 := by
    have hmap : f A.det = B.det := f.map_det A
    simpa [f, hdet0] using hmap
  constructor
  · intro h1
    rw [h1] at hdet
    exact absurd hdet (by decide)
  · intro h1
    rw [h1] at hdet
    exact absurd hdet (by decide)
