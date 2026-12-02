import OMAStatements.S_mo_496984

theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  rintro ⟨F, g, hdiff, hsq⟩
  let R : ℝ := ((F.sup (fun w => ⌈‖w‖⌉₊) : ℕ) : ℝ) + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  let z : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_not_mem : ∀ θ : ℝ, z θ ∉ F := by
    intro θ hmem
    have hle : ‖z θ‖ ≤ ((F.sup (fun w => ⌈‖w‖⌉₊) : ℕ) : ℝ) := by
      calc
        ‖z θ‖ ≤ (⌈‖z θ‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((F.sup (fun w => ⌈‖w‖⌉₊) : ℕ) : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun w => (⌈‖w‖⌉₊ : ℕ)) hmem
    have hnorm : ‖z θ‖ = R := by
      simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  let h : ℝ → ℂ := fun θ => g (z θ) * Complex.exp (-(θ : ℂ) / 2 * Complex.I)
  have hcont : Continuous h := by
    have hz_cont : Continuous z := by fun_prop
    have hg_cont : Continuous (fun θ => g (z θ)) :=
      hdiff.continuousOn.comp_continuous hz_cont (fun θ => hz_not_mem θ)
    exact hg_cont.mul (by fun_prop)
  have hhsq : ∀ θ : ℝ, h θ ^ 2 = (R : ℂ) := by
    intro θ
    simp only [h, mul_pow]
    rw [hsq (z θ) (hz_not_mem θ)]
    simp only [z, ← Complex.exp_nat_mul]
    rw [mul_assoc, ← Complex.exp_add]
    have hexp : (θ : ℂ) * Complex.I + (2 : ℕ) * (-(θ : ℂ) / 2 * Complex.I) = 0 := by
      push_cast; ring
    rw [hexp, Complex.exp_zero, mul_one]
  have hh0_ne : h 0 ≠ 0 := by
    intro h0
    have := hhsq 0
    rw [h0, zero_pow (by omega)] at this
    have hR0 : (R : ℂ) = 0 := this.symm
    exact ne_of_gt hRpos (Complex.ofReal_eq_zero.mp hR0)
  have hclopen : IsClopen {θ : ℝ | h θ = h 0} := by
    constructor
    · exact isClosed_eq hcont continuous_const
    · have hcompl : {θ : ℝ | h θ = h 0}ᶜ = {θ : ℝ | h θ = -h 0} := by
        ext θ
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
        have hdiff0 : (h θ - h 0) * (h θ + h 0) = 0 := by
          linear_combination hhsq θ - hhsq 0
        constructor
        · intro hne
          have hadd : h θ + h 0 = 0 := (mul_eq_zero.mp hdiff0).resolve_left (sub_ne_zero.mpr hne)
          exact eq_neg_of_add_eq_zero_left hadd
        · intro hneg heq
          rw [heq] at hneg
          have : (2 : ℂ) * h 0 = 0 := by linear_combination hneg
          exact hh0_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_eq hcont continuous_const
  have hall : {θ : ℝ | h θ = h 0} = Set.univ :=
    hclopen.eq_univ ⟨0, rfl⟩
  have h2pi : h (2 * Real.pi) = h 0 := by
    have : (2 * Real.pi) ∈ {θ : ℝ | h θ = h 0} := by rw [hall]; trivial
    exact this
  have h2pi_neg : h (2 * Real.pi) = -h 0 := by
    simp only [h, z, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, neg_zero, zero_div]
    have hz2 : Complex.exp ((2 * (Real.pi : ℂ)) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
    have he2 : Complex.exp (-(2 * (Real.pi : ℂ)) / 2 * Complex.I) = -1 := by
      have : -(2 * (Real.pi : ℂ)) / 2 * Complex.I = -((Real.pi : ℂ) * Complex.I) := by ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hz2, mul_one, he2]
    ring
  rw [h2pi_neg] at h2pi
  have : (2 : ℂ) * h 0 = 0 := by linear_combination -h2pi
  exact hh0_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
