import OMAStatements.S_mo_491527
import Mathlib

open OMA.S_mo_491527

theorem OMA.solution : type_of% @OMA.S_mo_491527.main := by
  constructor
  · intro n cube f g h φ x
    constructor
    · rintro ⟨r, hr, hsum⟩
      refine ⟨r, fun i => ((g i).eval x * r i)⁻¹, fun i => Real.sqrt (r i), ?_, ?_, ?_⟩
      · intro i
        have hi := (hr i).1
        unfold OMA.S_mo_491527.IsRadical at hi
        cases hci : cube i <;> simp only [hci, ↓reduceIte] at hi ⊢
        · exact ⟨hi.2, (Real.sq_sqrt hi.1).symm⟩
        · exact hi
      · intro i
        exact mul_inv_cancel₀ (hr i).2
      · rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_eq_mul_inv]
    · rintro ⟨r, v, z, hrz, hgv, hsum⟩
      refine ⟨r, ?_, ?_⟩
      · intro i
        have hi := hrz i
        refine ⟨?_, ?_⟩
        · unfold OMA.S_mo_491527.IsRadical
          cases hci : cube i <;> simp only [hci, ↓reduceIte] at hi ⊢
          · exact ⟨hi.2 ▸ sq_nonneg (z i), hi.1⟩
          · exact hi
        · intro hzero
          have h1 := hgv i
          rw [hzero, zero_mul] at h1
          exact zero_ne_one h1
      · rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnz : (g i).eval x * r i ≠ 0 := by
          intro hzero
          have h1 := hgv i
          rw [hzero, zero_mul] at h1
          exact zero_ne_one h1
        have hv : v i = ((g i).eval x * r i)⁻¹ := by
          have h1 := hgv i
          calc v i = ((g i).eval x * r i)⁻¹ * ((g i).eval x * r i * v i) := by
                rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
            _ = ((g i).eval x * r i)⁻¹ := by rw [h1, mul_one]
        rw [hv, div_eq_mul_inv]
  · refine ⟨Polynomial.X, 1, Polynomial.X ^ 2, 1, ?_, ?_⟩
    · refine ⟨-1, by norm_num, by norm_num, ?_⟩
      simp [Real.sqrt_one]
      norm_num
    · intro P hP
      have hpos : ∀ x : ℝ, 0 < x → P.IsRoot x := by
        intro x hx
        refine hP x (by simp; positivity) (by simp) ?_
        simp only [Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, one_mul,
          Real.sqrt_sq hx.le]
        exact div_self hx.ne'
      have hinf : {x : ℝ | P.IsRoot x}.Infinite :=
        (Set.Ioi_infinite (0 : ℝ)).mono hpos
      exact Polynomial.eq_zero_of_infinite_isRoot P hinf
