import OMAStatements.S_mo_350878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have hrhs : ∀ (z : ℂ) (v : ℂ), v ≠ 0 →
      ((0 : ℂ →L[ℂ] ℂ) + (0 : ℂ →L[ℂ] ℂ).adjoint) v = z • v → 0 ≤ z.re := by
    intro z v hv hzv
    simp only [map_zero, add_zero, ContinuousLinearMap.zero_apply, smul_eq_mul] at hzv
    have hz : z = 0 := (mul_eq_zero.mp hzv.symm).resolve_right hv
    simp [hz]
  have hlhs := (h ℂ 0).mpr hrhs 1 zero_lt_one
  simp [NormedSpace.exp_zero, norm_one] at hlhs
