import OMAStatements.S_mo_422031
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro heq
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) := ⟨!![1, 1; 0, 1], by decide⟩
  have hg_rhs : g ∈ {h : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) |
      ∀ s ∈ OMA.S_mo_422031.Sk, h * s = s * h} := by
    rintro s ⟨t, ht⟩
    have hu (u : (ZMod 2)ˣ) : (u : ZMod 2) = 1 := by
      have hcases : (u : ZMod 2) = 0 ∨ (u : ZMod 2) = 1 := by
        generalize (u : ZMod 2) = v
        fin_cases v
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hcases.resolve_left u.ne_zero
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_422031.diag, hu, Matrix.one_apply]
    rw [hs1, mul_one, one_mul]
  rw [← heq] at hg_rhs
  let p : Polynomial OMA.S_mo_422031.K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      dsimp [p]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hnat), hnat]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  have hα_eq : α ^ 2 + α + 1 = 0 := by
    change p.eval α = 0 at hα
    simpa [p] using hα
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα_eq
    norm_num at hα_eq
  let t : OMA.S_mo_422031.Kˣ := Units.mk0 α hα0
  have hmem : ∀ u : OMA.S_mo_422031.Kˣ,
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) OMA.S_mo_422031.K) *
        OMA.S_mo_422031.diag u = OMA.S_mo_422031.diag u *
          (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) OMA.S_mo_422031.K) := hg_rhs
  have hcomm := hmem t
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) OMA.S_mo_422031.K => M 0 1) hcomm
  simp only [g, OMA.S_mo_422031.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, map_one, map_zero, one_mul, zero_mul, mul_zero,
    mul_one, add_zero, zero_add] at h01
  have hsq : α ^ 2 = 1 := by
    have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
    have h2 : α⁻¹ = α := by simpa [t] using h01
    calc α ^ 2 = α * α := sq α
      _ = α * α⁻¹ := congrArg (α * ·) h2.symm
      _ = 1 := h1
  have htwo : (1 : OMA.S_mo_422031.K) + 1 = 0 := by
    have h2z : (1 : ZMod 2) + 1 = 0 := by decide
    have := congrArg (algebraMap (ZMod 2) OMA.S_mo_422031.K) h2z
    simpa using this
  have hα0' : α = 0 := by
    calc α = (1 + 1) + α := by rw [htwo, zero_add]
      _ = α ^ 2 + α + 1 := by rw [hsq]; ring
      _ = 0 := hα_eq
  exact hα0 hα0'
