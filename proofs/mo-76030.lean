import OMAStatements.S_mo_76030

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum :
      ∑ a ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (orderOf ((a : ℕ) : ZMod p) : ℚ) =
      ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
    have hbij :
        ∑ a ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (orderOf ((a : ℕ) : ZMod p) : ℚ) =
        ∑ u : (ZMod p)ˣ, (1 : ℚ) / (orderOf u : ℚ) := by
      refine Finset.sum_nbij'
        (fun a => if h : (a : ZMod p) ≠ 0 then Units.mk0 (a : ZMod p) h else 1)
        (fun u => (u : ZMod p).val) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _
        rw [Finset.mem_Icc]
        have hlt : (u : ZMod p).val < p := ZMod.val_lt _
        have hpos : 0 < (u : ZMod p).val := by
          by_contra h0
          have hv : (u : ZMod p).val = 0 := by omega
          have hu0 : (u : ZMod p) = 0 := by
            rw [← ZMod.natCast_zmod_val (u : ZMod p), hv, Nat.cast_zero]
          exact u.ne_zero hu0
        omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        have hne : (a : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
          have hle : p ≤ a := Nat.le_of_dvd (by omega) hdvd
          omega
        rw [dif_pos hne]
        exact ZMod.val_natCast_of_lt (by have := hp.two_le; omega)
      · intro u _
        have hne : (((u : ZMod p).val : ℕ) : ZMod p) ≠ 0 := by
          rw [ZMod.natCast_zmod_val]; exact u.ne_zero
        rw [dif_pos hne]
        apply Units.ext
        exact ZMod.natCast_zmod_val _
      · intro a ha
        rw [Finset.mem_Icc] at ha
        have hne : (a : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
          have hle : p ≤ a := Nat.le_of_dvd (by omega) hdvd
          omega
        rw [dif_pos hne]
        have ho : orderOf (a : ZMod p) = orderOf (Units.mk0 (a : ZMod p) hne) :=
          orderOf_units (y := Units.mk0 (a : ZMod p) hne)
        rw [ho]
    rw [hbij]
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hmaps : ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ), orderOf u ∈ (p - 1).divisors := by
      intro u _
      rw [Nat.mem_divisors]
      exact ⟨by rw [← hcard]; exact orderOf_dvd_card, by have := hp.two_le; omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hfib : ((Finset.univ : Finset (ZMod p)ˣ).filter (fun u => orderOf u = d)).card = Nat.totient d := by
      have hdvd : d ∣ Fintype.card (ZMod p)ˣ := by
        rw [hcard]; exact Nat.dvd_of_mem_divisors hd
      exact IsCyclic.card_orderOf_eq_totient hdvd
    calc
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = d), (1 : ℚ) / (orderOf u : ℚ)
        = ∑ _u ∈ Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = d), (1 : ℚ) / (d : ℚ) := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [(Finset.mem_filter.mp hu).2]
      _ = ((Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = d)).card : ℚ) * ((1 : ℚ) / (d : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient d : ℚ) / (d : ℚ) := by
            rw [hfib]; ring
  calc
    ((p : ℚ) - 1) * ∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ)
      = ((p : ℚ) - 1) ^ 2 * ∑ a ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (orderOf ((a : ℕ) : ZMod p) : ℚ) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = ((p : ℚ) - 1) ^ 2 * ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
          rw [hsum]
