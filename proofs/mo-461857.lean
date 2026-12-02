import OMAStatements.S_mo_461857

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_461857.main := by
  let H₂ : Polynomial ℝ := X ^ 2 - 1
  let H₄ : Polynomial ℝ := X ^ 4 - C 6 * X ^ 2 + C 3
  let F : ℝ → Polynomial ℝ := fun t =>
    C 3 + C (6 * Real.exp (-4 * t)) * H₂ + C (Real.exp (-16 * t)) * H₄
  have hdegH2 : H₂.natDegree ≤ 2 := by
    dsimp only [H₂]
    exact le_trans (natDegree_sub_le _ _) (by simp)
  have hdegH4 : H₄.natDegree ≤ 4 := by
    dsimp only [H₄]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_mul_le) (by simp)
  have hop_add : ∀ p q : Polynomial ℝ,
      OMA.S_mo_461857.operator (p + q) =
        OMA.S_mo_461857.operator p + OMA.S_mo_461857.operator q := by
    intro p q; unfold OMA.S_mo_461857.operator; simp [mul_add]; ring
  have hop_C_mul : ∀ (c : ℝ) (p : Polynomial ℝ),
      OMA.S_mo_461857.operator (C c * p) = C c * OMA.S_mo_461857.operator p := by
    intro c p; unfold OMA.S_mo_461857.operator; simp; ring
  have hop_C : ∀ c : ℝ, OMA.S_mo_461857.operator (C c) = 0 := by
    intro c; unfold OMA.S_mo_461857.operator; simp
  have hop_H2 : OMA.S_mo_461857.operator H₂ = C 2 * H₂ := by
    unfold OMA.S_mo_461857.operator
    dsimp only [H₂]
    norm_num [derivative_sub, derivative_pow, derivative_mul] <;> ring
  have hop_H4 : OMA.S_mo_461857.operator H₄ = C 4 * H₄ := by
    unfold OMA.S_mo_461857.operator
    dsimp only [H₄]
    simp [map_ofNat]
    ring
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [F]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact hdegH2.trans (by omega))
    · exact le_trans natDegree_mul_le (by simpa using hdegH4)
  · intro x
    have h0 : (F 0).eval x = x ^ 4 := by
      simp [F, H₂, H₄]; ring
    rw [h0]
    positivity
  · intro t x
    have hop2 : -(OMA.S_mo_461857.operator (OMA.S_mo_461857.operator (F t))).eval x =
        (-24 * Real.exp (-4 * t)) * (x ^ 2 - 1) + (-16 * Real.exp (-16 * t)) * (x ^ 4 - 6 * x ^ 2 + 3) := by
      have h1 : OMA.S_mo_461857.operator (F t) =
          C (12 * Real.exp (-4 * t)) * H₂ + C (4 * Real.exp (-16 * t)) * H₄ := by
        dsimp only [F]
        rw [hop_add, hop_add, hop_C, zero_add, hop_C_mul, hop_C_mul, hop_H2, hop_H4]
        simp only [← mul_assoc, ← C_mul]
        ring
      have h2 : OMA.S_mo_461857.operator (OMA.S_mo_461857.operator (F t)) =
          C (24 * Real.exp (-4 * t)) * H₂ + C (16 * Real.exp (-16 * t)) * H₄ := by
        rw [h1, hop_add, hop_C_mul, hop_C_mul, hop_H2, hop_H4]
        simp only [← mul_assoc, ← C_mul]
        ring
      rw [h2]
      simp [H₂, H₄]
      ring
    rw [hop2]
    have hfun : (fun s => (F s).eval x) =
        fun s => 3 + 6 * Real.exp (-4 * s) * (x ^ 2 - 1) +
          Real.exp (-16 * s) * (x ^ 4 - 6 * x ^ 2 + 3) := by
      funext s; simp [F, H₂, H₄]
    rw [hfun]
    have hd1 : HasDerivAt (fun s => Real.exp (-4 * s)) (Real.exp (-4 * t) * (-4)) t :=
      ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp.congr_deriv (by simp [id])
    have hd2 : HasDerivAt (fun s => Real.exp (-16 * s)) (Real.exp (-16 * t) * (-16)) t :=
      ((hasDerivAt_id t).const_mul (-16 : ℝ)).exp.congr_deriv (by simp [id])
    have hd := ((hasDerivAt_const t (3 : ℝ)).add ((hd1.const_mul 6).mul_const (x ^ 2 - 1))).add
      (hd2.mul_const (x ^ 4 - 6 * x ^ 2 + 3))
    exact hd.congr_deriv (by ring)
  · refine ⟨Real.log (4 / 3) / 4, 0, ?_, ?_⟩
    · have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      linarith
    · have he1 : Real.exp (-4 * (Real.log (4 / 3) / 4)) = 3 / 4 := by
        rw [show -4 * (Real.log (4 / 3) / 4) = -Real.log (4 / 3) by ring,
            Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have he2 : Real.exp (-16 * (Real.log (4 / 3) / 4)) = 81 / 256 := by
        rw [show -16 * (Real.log (4 / 3) / 4) = ((4 : ℕ) : ℝ) * (-4 * (Real.log (4 / 3) / 4)) by
              push_cast; ring,
            Real.exp_nat_mul, he1]
        norm_num
      simp only [F, H₂, H₄, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one,
        he1, he2]
      norm_num
