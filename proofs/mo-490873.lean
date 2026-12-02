import OMAStatements.S_mo_490873

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  classical
  intro G _ _ 
  have conv (f g : MonoidAlgebra ℤ G) (x : G) :
      (f * g).coeff x = ∑ y : G, f.coeff y * g.coeff (y⁻¹ * x) := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
    simp
  constructor
  · intro A f g hf hg a ha x
    rw [conv, conv]
    refine Fintype.sum_equiv (a.symm.toEquiv) _ _ (fun y => ?_)
    obtain ⟨z, rfl⟩ := a.surjective y
    simpa [← map_inv, ← map_mul, hf a ha, hg a ha]
  · intro H f g hf hg l hl r hr x
    rw [conv, conv]
    refine Fintype.sum_equiv (Equiv.mulLeft l⁻¹) _ _ (fun y => ?_)
    obtain ⟨z, rfl⟩ := (Equiv.mulLeft l).surjective y
    change f.coeff (l*z) * g.coeff ((l*z)⁻¹*(l*x*r)) =
      f.coeff (l⁻¹*(l*z)) * g.coeff ((l⁻¹*(l*z))⁻¹*x)
    rw [show (l*z)⁻¹*(l*x*r) = 1 * (z⁻¹*x) * r by group,
      show l⁻¹ * (l*z) = z by group,
      hg 1 H.one_mem r hr (z⁻¹*x)]
    simpa using congrArg (fun n : ℤ => n * g.coeff (z⁻¹*x)) (hf l hl 1 H.one_mem z)
