import OMAStatements.S_mo_421717

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  let p : Polynomial ℚ := X ^ 2 + C a * X + C b
  have hd : p.natDegree = 2 := by
    simpa only [map_one, one_mul] using
      (natDegree_quadratic (b := a) (c := b) (one_ne_zero : (1 : ℚ) ≠ 0))
  have hm : p.Monic := by
    rw [Monic, leadingCoeff, hd]
    norm_num [p, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  have h₀ : p.coeff 0 = b := by
    norm_num [p, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  have h₁ : p.coeff 1 = a := by
    norm_num [p, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  have h := hm.not_irreducible_iff_exists_add_mul_eq_coeff hd
  rw [h₀, h₁] at h
  change Irreducible p ↔ b = 1
  rcases hb with hb | hb
  · have hp : ¬ Irreducible p := h.mpr ⟨0, a, by simp [hb], by simp⟩
    rw [iff_false_intro hp, hb]
    norm_num
  · refine ⟨fun _ => hb, fun _ => ?_⟩
    by_contra hp
    obtain ⟨u, v, hmul, hadd⟩ := h.mp hp
    have hbound : (u + v) ^ 2 ≤ 1 := by
      rw [← hadd]
      rcases ha with ha | ha <;> norm_num [ha]
    nlinarith [sq_nonneg (u - v)]
