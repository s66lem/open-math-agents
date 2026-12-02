import OMAStatements.S_mo_370883

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  let A (p : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    !![p.1,p.2,0; p.2,-p.1,0; 0,0,0]
  let F : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    ⟨⟨A, by intro p q; ext i j; fin_cases i <;> fin_cases j <;> simp [A, add_comm, add_left_comm, add_assoc]⟩,
      by intro r p; ext i j; fin_cases i <;> fin_cases j <;> simp [A]⟩
  have hF : Function.Injective F := by
    intro p q h
    exact Prod.ext (by simpa [F, A] using congrFun (congrFun h 0) 0)
      (by simpa [F, A] using congrFun (congrFun h 0) 1)
  refine ⟨LinearMap.range F, ?_, ?_, ?_⟩
  · rw [← (LinearEquiv.ofInjective F hF).finrank_eq]
    simp [Module.finrank_prod]
  · rintro _ ⟨p, rfl⟩
    change (A p).IsSymm ∧ (A p).trace = 0
    constructor
    · change (A p).transpose = A p
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [A, Matrix.trace, Fin.sum_univ_three]
  · rintro _ ⟨p, rfl⟩ hp
    have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra! hn
      have h₁ : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h₂ : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp (by rw [show p = 0 by exact Prod.ext h₁ h₂, map_zero])
    let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    have hr₂ : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨-r, 0, r, by linarith, hr, ?_⟩
    change (A p).charpoly = _
    have he : (C r : ℝ[X]) ^ 2 = C p.1 ^ 2 + C p.2 ^ 2 := by
      rw [← map_pow, ← map_pow, ← map_pow, ← map_add, hr₂]
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, A, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply]
    linear_combination X * he
