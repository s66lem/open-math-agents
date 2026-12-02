import OMAStatements.S_mo_359679

theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  intro p hp hinj
  haveI : Fact p.Prime := ⟨hp⟩
  let x : OMA.S_mo_359679.RootPolynomialRing p :=
    OMA.S_mo_359679.rootMonomial p 1 ^ (p - 1)
  have hxp_eq : x ^ p = OMA.S_mo_359679.rootMonomial p 0 ^ (p - 1) := by
    have hstep : OMA.S_mo_359679.rootMonomial p 1 ^ p = OMA.S_mo_359679.rootMonomial p 0 := by
      simp only [OMA.S_mo_359679.rootMonomial, AddMonoidAlgebra.single_pow, one_pow]
      congr 1
      apply Subtype.ext
      simp only [OMA.S_mo_359679.rootExponent, AddSubmonoid.coe_nsmul, nsmul_eq_mul, pow_one,
        pow_zero, div_one]
      have hp0 : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact mul_one_div_cancel hp0
    calc x ^ p = (OMA.S_mo_359679.rootMonomial p 1 ^ (p - 1)) ^ p := rfl
      _ = (OMA.S_mo_359679.rootMonomial p 1 ^ p) ^ (p - 1) := by
            rw [← pow_mul, ← pow_mul, mul_comm]
      _ = OMA.S_mo_359679.rootMonomial p 0 ^ (p - 1) := by rw [hstep]
  have hxp_mem : x ^ p ∈ OMA.S_mo_359679.quotientIdeal p := by
    rw [hxp_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hmk_pow :
      (Ideal.Quotient.mk (OMA.S_mo_359679.quotientIdeal p) x) ^ p =
        (Ideal.Quotient.mk (OMA.S_mo_359679.quotientIdeal p) 0) ^ p := by
    rw [← map_pow, ← map_pow, zero_pow hp.ne_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hxp_mem,
      map_zero]
  have hx0 : Ideal.Quotient.mk (OMA.S_mo_359679.quotientIdeal p) x = 0 := by
    simpa [map_zero] using hinj hmk_pow
  have hx_mem : x ∈ OMA.S_mo_359679.quotientIdeal p :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx0
  rw [OMA.S_mo_359679.quotientIdeal, Ideal.mem_span_singleton] at hx_mem
  obtain ⟨q, hq⟩ := hx_mem
  have hx_single : x = AddMonoidAlgebra.single ((p - 1) • OMA.S_mo_359679.rootExponent p 1) 1 := by
    simp [x, OMA.S_mo_359679.rootMonomial, AddMonoidAlgebra.single_pow]
  have h0_single : OMA.S_mo_359679.rootMonomial p 0 ^ (p - 1) =
      AddMonoidAlgebra.single ((p - 1) • OMA.S_mo_359679.rootExponent p 0) 1 := by
    simp [OMA.S_mo_359679.rootMonomial, AddMonoidAlgebra.single_pow]
  let e1 : OMA.S_mo_359679.exponents p := (p - 1) • OMA.S_mo_359679.rootExponent p 1
  let e0 : OMA.S_mo_359679.exponents p := (p - 1) • OMA.S_mo_359679.rootExponent p 0
  have hcoeff := congrArg (fun f : OMA.S_mo_359679.RootPolynomialRing p => f.coeff e1) hq
  rw [hx_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, h0_single] at hcoeff
  have hzero :
      (AddMonoidAlgebra.single e0 (1 : ZMod p) * q).coeff e1 = 0 := by
    apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
    intro a₂ hadd
    have hval := congrArg (Subtype.val : OMA.S_mo_359679.exponents p → ℚ≥0) hadd
    simp only [e0, e1, OMA.S_mo_359679.rootExponent, AddSubmonoid.coe_add, AddSubmonoid.coe_nsmul,
      nsmul_eq_mul, pow_zero, pow_one, div_one] at hval
    have hge : ((p - 1 : ℕ) : ℚ≥0) ≤ ((p - 1 : ℕ) : ℚ≥0) * 1 + (a₂ : ℚ≥0) := by
      simp
    have hlt : ((p - 1 : ℕ) : ℚ≥0) * (1 / (p : ℚ≥0)) < ((p - 1 : ℕ) : ℚ≥0) := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : (0 : ℚ≥0) < ((p - 1 : ℕ) : ℚ≥0) := by
        exact_mod_cast (show 0 < p - 1 by omega)
      have h1lt : (1 : ℚ≥0) / (p : ℚ≥0) < 1 := by
        rw [div_lt_one (by exact_mod_cast hp.pos)]
        exact_mod_cast hp.one_lt
      simpa using mul_lt_mul_of_pos_left h1lt hpos
    exact (ne_of_lt (lt_of_lt_of_le hlt hge)) hval.symm
  change (1 : ZMod p) = (AddMonoidAlgebra.single e0 1 * q).coeff e1 at hcoeff
  rw [hzero] at hcoeff
  exact one_ne_zero hcoeff
