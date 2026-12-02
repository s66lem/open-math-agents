import OMAStatements.S_mo_356194

open OMA.S_mo_356194

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨m⟩
    letI : Module R ℤ := m
    have he (r : R) (z : ℤ) : r • z = z * (r • (1 : ℤ)) := by
      have hz : z • (1 : ℤ) = z := by simp
      calc
        r • z = r • (z • (1 : ℤ)) := congrArg (r • ·) hz.symm
        _ = z • (r • (1 : ℤ)) := smul_comm _ _ _
        _ = z * (r • (1 : ℤ)) := Int.zsmul_eq_mul _ _
    refine ⟨{ toFun := fun r => r • (1 : ℤ)
              map_one' := one_smul R _
              map_zero' := zero_smul R _
              map_add' := fun r s => add_smul r s _
              map_mul' := fun r s => by
                change (r * s) • (1 : ℤ) = (r • (1 : ℤ)) * (s • (1 : ℤ))
                simpa only [mul_smul, he r (s • (1 : ℤ)), mul_comm] }⟩
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
