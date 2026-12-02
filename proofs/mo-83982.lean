import OMAStatements.S_mo_83982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83982.main := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨g, hgQ, hguv⟩
  have hchar_v : ∀ w : Fin 9 → ℤ,
      (w ⬝ᵥ (OMA.S_mo_83982.Q.mulVec w)) % 2 = (w ⬝ᵥ (OMA.S_mo_83982.Q.mulVec OMA.S_mo_83982.v)) % 2 := by
    intro w
    have h1 : w ⬝ᵥ (OMA.S_mo_83982.Q.mulVec w) =
        w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 - w 8 ^ 2 := by
      simp [OMA.S_mo_83982.Q, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Fin.sum_univ_succ]
      ring
    have h2 : w ⬝ᵥ (OMA.S_mo_83982.Q.mulVec OMA.S_mo_83982.v) =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 - 3 * w 8 := by
      simp [OMA.S_mo_83982.Q, OMA.S_mo_83982.v, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Fin.sum_univ_succ]
      ring
    rw [h1, h2]
    have hsq : ∀ a : ℤ, (a ^ 2 - a) % 2 = 0 := fun a => by
      have : a ^ 2 - a = a * (a - 1) := by ring
      rw [this]
      rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
      · have he : a * (a - 1) = 2 * (k * (a - 1)) := by
          calc a * (a - 1) = (2 * k) * (a - 1) := by congr 1; omega
            _ = _ := by ring
        rw [he]
        omega
      · have he : a * (a - 1) = 2 * (a * k) := by
          calc a * (a - 1) = a * (2 * k) := by congr 1; omega
            _ = _ := by ring
        rw [he]
        omega
    have hdiff : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 - w 8 ^ 2) -
        (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 - 3 * w 8) =
        (w 0 ^ 2 - w 0) + (w 1 ^ 2 - w 1) + (w 2 ^ 2 - w 2) + (w 3 ^ 2 - w 3) +
        (w 4 ^ 2 - w 4) + (w 5 ^ 2 - w 5) + (w 6 ^ 2 - w 6) + (w 7 ^ 2 - w 7) -
        (w 8 ^ 2 - w 8) + 2 * w 8 := by ring
    have h0 := hsq (w 0)
    have h3 := hsq (w 1)
    have h4 := hsq (w 2)
    have h5 := hsq (w 3)
    have h6 := hsq (w 4)
    have h7 := hsq (w 5)
    have h8 := hsq (w 6)
    have h9 := hsq (w 7)
    have h10 := hsq (w 8)
    omega
  have hQ_pres : ∀ x y : Fin 9 → ℤ,
      (g.mulVec x) ⬝ᵥ (OMA.S_mo_83982.Q.mulVec (g.mulVec y)) = x ⬝ᵥ (OMA.S_mo_83982.Q.mulVec y) := by
    intro x y
    calc
      (g.mulVec x) ⬝ᵥ (OMA.S_mo_83982.Q.mulVec (g.mulVec y))
          = x ⬝ᵥ (g.transpose.mulVec (OMA.S_mo_83982.Q.mulVec (g.mulVec y))) :=
          by rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm (g.mulVec x)]
      _ = x ⬝ᵥ ((g.transpose * OMA.S_mo_83982.Q * g).mulVec y) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ (OMA.S_mo_83982.Q.mulVec y) := by rw [hgQ]
  have hdet_g : g.det = 1 ∨ g.det = -1 := by
    have hdetQ : OMA.S_mo_83982.Q.det = -1 := by
      simp [OMA.S_mo_83982.Q, Matrix.det_diagonal, Fin.prod_univ_succ]
    have h1 := congr_arg Matrix.det hgQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ] at h1
    have hsq : g.det ^ 2 = 1 := by nlinarith
    rcases mul_eq_zero.mp (show (g.det - 1) * (g.det + 1) = 0 by nlinarith) with h | h
    · left; linarith
    · right; linarith
  have hunit_g : IsUnit g.det := by
    rcases hdet_g with h | h <;> rw [h]
    · exact isUnit_one
    · exact isUnit_one.neg
  let e0 : Fin 9 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]
  have he0_self : e0 ⬝ᵥ (OMA.S_mo_83982.Q.mulVec e0) = 1 := by decide
  have he0_u : e0 ⬝ᵥ (OMA.S_mo_83982.Q.mulVec OMA.S_mo_83982.u) = 0 := by decide
  rcases hguv with hgu | hgv
  · have h1 := hchar_v (g.mulVec e0)
    rw [hQ_pres e0 e0, ← hgu, hQ_pres e0 OMA.S_mo_83982.u, he0_self, he0_u] at h1
    omega
  · let w : Fin 9 → ℤ := g⁻¹.mulVec e0
    have hgw : g.mulVec w = e0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g hunit_g, Matrix.one_mulVec]
    have h1 := hchar_v w
    rw [← hQ_pres w w, ← hQ_pres w OMA.S_mo_83982.v, hgw, hgv, he0_self, he0_u] at h1
    omega
