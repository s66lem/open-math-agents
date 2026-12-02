import OMAStatements.S_mo_295932
open OMA.S_mo_295932

open scoped TensorProduct

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private def e (i j : Fin 2) : Mat := Matrix.single i j 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro h
  let u : Fin 2 → Mat := fun i => e i 0
  let v : Fin 2 → Mat := fun i => e 0 i
  have hu (a : Mat) (i : Fin 2) :
      a * u i = a 0 i • u 0 + a 1 i • u 1 := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [u, e, Matrix.mul_apply, Fin.sum_univ_two]
  have hv (a : Mat) (i : Fin 2) :
      v i * a = a i 0 • v 0 + a i 1 • v 1 := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [v, e, Matrix.mul_apply, Fin.sum_univ_two]
  have hbalance (a : Mat) :
      (∑ i, (a * u i) ⊗ₜ[ℚ] v i) = ∑ i, u i ⊗ₜ[ℚ] (v i * a) := by
    simp only [hu, hv, Fin.sum_univ_two, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel
  have hunit : (∑ i, u i * v i) = 1 := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [u, v, e, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply]
  let x := e 1 0
  have hzero (y : Mat) : (∑ i, u i * (x*y) * v i) = 0 := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [x, u, v, e, Fin.sum_univ_two, Matrix.mul_apply]
  have hX : x = 0 :=
    (h ℚ Mat 2 u v hbalance hunit).2 x (fun y => by
      unfold t
      rw [hzero y]
      rw [dif_pos (Subalgebra.zero_mem _)]
      exact map_zero _)
  have he := congrArg (fun a : Mat => a 1 0) hX
  norm_num [x, e] at he
