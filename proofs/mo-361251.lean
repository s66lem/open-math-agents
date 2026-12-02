import OMAStatements.S_mo_361251

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfdeg hgdeg hmap hodd
  have hf2 : f.degree = 2 := by rw [Polynomial.degree_eq_natDegree hf.ne_zero, hfdeg]; rfl
  have hg2 : g.degree = 2 := by rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgdeg]; rfl
  rw [Polynomial.discr_of_degree_eq_two hf2] at hodd
  rw [Polynomial.discr_of_degree_eq_two hf2, Polynomial.discr_of_degree_eq_two hg2]
  have hf_lc : f.coeff 2 = 1 := by rw [← hfdeg]; exact hf.leadingCoeff
  have hg_lc : g.coeff 2 = 1 := by rw [← hgdeg]; exact hg.leadingCoeff
  rw [hf_lc] at hodd
  rw [hf_lc, hg_lc]
  have h1 : (f.coeff 1 : ZMod 2) = (g.coeff 1 : ZMod 2) := by
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hmap
    simpa [Polynomial.coeff_map] using this
  have h0 : (f.coeff 0 : ZMod 2) = (g.coeff 0 : ZMod 2) := by
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hmap
    simpa [Polynomial.coeff_map] using this
  have hdvd1 : (2 : ℤ) ∣ f.coeff 1 - g.coeff 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff 1 - g.coeff 1) 2).mp
    push_cast
    rw [h1, sub_self]
  have hdvd0 : (2 : ℤ) ∣ f.coeff 0 - g.coeff 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff 0 - g.coeff 0) 2).mp
    push_cast
    rw [h0, sub_self]
  obtain ⟨k1, hk1⟩ := hdvd1
  obtain ⟨k0, hk0⟩ := hdvd0
  obtain ⟨m, hm⟩ := hodd
  have hb1_odd : ∃ q1 : ℤ, f.coeff 1 = 2 * q1 + 1 := by
    rcases Int.even_or_odd (f.coeff 1) with ⟨r, hr⟩ | ⟨q1, hq1⟩
    · exfalso
      have he : f.coeff 1 ^ 2 - 4 * f.coeff 0 * 1 =
          2 * (2 * r ^ 2 - 2 * f.coeff 0) := by
        rw [hr]
        ring
      omega
    · exact ⟨q1, hq1⟩
  obtain ⟨q1, hq1⟩ := hb1_odd
  have hq2 : g.coeff 1 = 2 * (q1 - k1) + 1 := by linarith
  have hc1 : f.coeff 0 = g.coeff 0 + 2 * k0 := by linarith
  rw [Int.modEq_iff_dvd]
  have h8 : ∀ q : ℤ, (8 : ℤ) ∣ 4 * (q * (q + 1)) := by
    intro q
    rcases Int.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (2 * r + 1), ?_⟩
      rw [hr]
      ring
    · refine ⟨(2 * r + 1) * (r + 1), ?_⟩
      rw [hr]
      ring
  obtain ⟨u1, hu1⟩ := h8 q1
  obtain ⟨u2, hu2⟩ := h8 (q1 - k1)
  refine ⟨u2 - u1 + k0, ?_⟩
  rw [hq1, hq2, hc1]
  linear_combination hu2 - hu1
