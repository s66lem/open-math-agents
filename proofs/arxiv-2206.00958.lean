import OMAStatements.S_arxiv_2206_00958

private lemma gcd_pow_sub_one (p : ℕ) (_hp : 1 < p) (k l : ℕ) :
    Nat.gcd (p ^ k - 1) (p ^ l - 1) = p ^ Nat.gcd k l - 1 :=
  Nat.pow_sub_one_gcd_pow_sub_one p k l

private lemma gcd_pow_add_one_sub_one (q : ℕ) (hq : 1 < q) (a : ℕ) :
    Nat.gcd (q ^ a + 1) (q - 1) = Nat.gcd 2 (q - 1) := by
  have hdvd : q - 1 ∣ q ^ a - 1 := by
    have := gcd_pow_sub_one q hq a 1
    simp only [Nat.gcd_one_right, pow_one] at this
    rw [← this]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨t, ht⟩ := hdvd
  have h1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
  have heq : q ^ a + 1 = (q - 1) * t + 2 := by omega
  rw [heq, Nat.gcd_mul_left_add_left]

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro p k l hp hk hl
  have hp1 : 1 < p := hp.one_lt
  have hpart1 : Nat.gcd (p ^ k - 1) (p ^ l - 1) = p ^ Nat.gcd k l - 1 :=
    gcd_pow_sub_one p hp1 k l
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  set a := k / d
  set b := l / d
  have hka : k = d * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
  have hlb : l = d * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hab_cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd_pos
  set q := p ^ d
  have hq1 : 1 < q := one_lt_pow₀ hp1 (by omega)
  have hpk : p ^ k = q ^ a := by rw [hka, pow_mul]
  have hpl : p ^ l = q ^ b := by rw [hlb, pow_mul]
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro hb_odd hp2
    rw [hpk, hpl]
    have hcop2a : (2 * a).Coprime b :=
      Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hb_odd) hab_cop
    have hdvd_sq : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ q - 1 := by
      have h1 : q ^ a + 1 ∣ q ^ (2 * a) - 1 := by
        have h2a : q ^ (2 * a) - 1 = (q ^ a - 1) * (q ^ a + 1) := by
          have hge : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
          zify [hge, Nat.one_le_pow (2 * a) q (by omega)]
          rw [mul_comm 2 a, pow_mul]
          ring
        exact ⟨q ^ a - 1, by rw [h2a, mul_comm]⟩
      have h2 : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ Nat.gcd (q ^ (2 * a) - 1) (q ^ b - 1) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
      rw [gcd_pow_sub_one q hq1 (2 * a) b, hcop2a.gcd_eq_one, pow_one] at h2
      exact h2
    have hle : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ Nat.gcd (q ^ a + 1) (q - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hdvd_sq
    rw [gcd_pow_add_one_sub_one q hq1 a] at hle
    have hq_even : Even q := by
      subst hp2
      exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hq_sub_odd : Odd (q - 1) := by
      obtain ⟨r, hr⟩ := hq_even
      exact ⟨r - 1, by omega⟩
    rw [Nat.coprime_two_left.mpr hq_sub_odd] at hle
    exact Nat.eq_one_of_dvd_one hle
  · intro hb_odd hp_odd
    rw [hpk, hpl]
    have hcop2a : (2 * a).Coprime b :=
      Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hb_odd) hab_cop
    have hdvd_sq : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ q - 1 := by
      have h1 : q ^ a + 1 ∣ q ^ (2 * a) - 1 := by
        have h2a : q ^ (2 * a) - 1 = (q ^ a - 1) * (q ^ a + 1) := by
          have hge : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
          zify [hge, Nat.one_le_pow (2 * a) q (by omega)]
          rw [mul_comm 2 a, pow_mul]
          ring
        exact ⟨q ^ a - 1, by rw [h2a, mul_comm]⟩
      have h2 : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ Nat.gcd (q ^ (2 * a) - 1) (q ^ b - 1) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
      rw [gcd_pow_sub_one q hq1 (2 * a) b, hcop2a.gcd_eq_one, pow_one] at h2
      exact h2
    have hle : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ 2 := by
      have h1 : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ Nat.gcd (q ^ a + 1) (q - 1) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hdvd_sq
      rw [gcd_pow_add_one_sub_one q hq1 a] at h1
      exact dvd_trans h1 (Nat.gcd_dvd_left 2 (q - 1))
    have h2_dvd : 2 ∣ Nat.gcd (q ^ a + 1) (q ^ b - 1) := by
      have hq_odd : Odd q := hp_odd.pow
      have hqa_odd : Odd (q ^ a) := hq_odd.pow
      have hqb_odd : Odd (q ^ b) := hq_odd.pow
      apply Nat.dvd_gcd
      · obtain ⟨r, hr⟩ := hqa_odd; exact ⟨r + 1, by omega⟩
      · obtain ⟨r, hr⟩ := hqb_odd; exact ⟨r, by omega⟩
    exact Nat.dvd_antisymm hle h2_dvd
  · intro hb_even
    rw [hpk, hpl]
    obtain ⟨m, hm⟩ := hb_even
    have hm2 : b = 2 * m := by omega
    have ha_odd : Odd a := by
      rw [← Nat.not_even_iff_odd]
      intro ha_even
      have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
      have h2b : 2 ∣ b := ⟨m, hm2⟩
      have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [hab_cop.gcd_eq_one] at h2g
      omega
    have hq_dvd1 : q + 1 ∣ q ^ a + 1 := by
      simpa using ha_odd.nat_add_dvd_pow_add_pow q 1
    have hq_dvd2 : q + 1 ∣ q ^ b - 1 := by
      rw [hm2, pow_mul]
      have h1 : q ^ 2 - 1 ∣ (q ^ 2) ^ m - 1 := by
        have := gcd_pow_sub_one (q ^ 2) (by nlinarith) m 1
        simp only [Nat.gcd_one_right, pow_one] at this
        rw [← this]
        exact Nat.gcd_dvd_left _ _
      have h2 : q + 1 ∣ q ^ 2 - 1 := ⟨q - 1, by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
        ring⟩
      exact dvd_trans h2 h1
    have hge : q + 1 ∣ Nat.gcd (q ^ a + 1) (q ^ b - 1) := Nat.dvd_gcd hq_dvd1 hq_dvd2
    have hdvd_sq : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ q ^ 2 - 1 := by
      have h1 : q ^ a + 1 ∣ q ^ (2 * a) - 1 := by
        have h2a : q ^ (2 * a) - 1 = (q ^ a - 1) * (q ^ a + 1) := by
          have hge1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
          zify [hge1, Nat.one_le_pow (2 * a) q (by omega)]
          rw [mul_comm 2 a, pow_mul]
          ring
        exact ⟨q ^ a - 1, by rw [h2a, mul_comm]⟩
      have h2 : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ Nat.gcd (q ^ (2 * a) - 1) (q ^ b - 1) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
      rw [gcd_pow_sub_one q hq1 (2 * a) b] at h2
      have hg2 : Nat.gcd (2 * a) b = 2 := by
        rw [hm2, Nat.gcd_mul_left]
        have hcop_am : a.Coprime m := Nat.Coprime.coprime_dvd_right (⟨2, by omega⟩ : m ∣ b) hab_cop
        rw [hcop_am.gcd_eq_one, mul_one]
      rw [hg2] at h2
      exact h2
    obtain ⟨t, ht⟩ := hge
    have hq2 : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [ht, hq2] at hdvd_sq
    have ht_dvd1 : t ∣ q - 1 := (mul_dvd_mul_iff_left (by omega : q + 1 ≠ 0)).mp hdvd_sq
    obtain ⟨u, hu⟩ := hq_dvd1
    have htu : t ∣ u := by
      have h1 : (q + 1) * t ∣ (q + 1) * u := by
        rw [← ht, ← hu]
        exact Nat.gcd_dvd_left _ _
      exact (mul_dvd_mul_iff_left (by omega : q + 1 ≠ 0)).mp h1
    have hcop_u : Nat.Coprime u (q - 1) := by
      have hu_eq : (u : ℤ) = ∑ j ∈ Finset.range a, (-1 : ℤ) ^ j * (q : ℤ) ^ j := by
        have hmul : ((q : ℤ) + 1) * (∑ j ∈ Finset.range a, (-1 : ℤ) ^ j * (q : ℤ) ^ j) =
            (q : ℤ) ^ a + 1 := by
          have hgeom := geom_sum_mul (-(q : ℤ)) a
          have hpow : (-(q : ℤ)) ^ a = -((q : ℤ) ^ a) := ha_odd.neg_pow (q : ℤ)
          have hsum : ∑ j ∈ Finset.range a, (-(q : ℤ)) ^ j =
              ∑ j ∈ Finset.range a, (-1 : ℤ) ^ j * (q : ℤ) ^ j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [neg_eq_neg_one_mul, mul_pow]
          rw [hsum, hpow] at hgeom
          linear_combination -hgeom
        have huZ : ((q : ℤ) + 1) * (u : ℤ) = (q : ℤ) ^ a + 1 := by
          exact_mod_cast hu.symm
        have hq1_ne : (q : ℤ) + 1 ≠ 0 := by omega
        exact mul_left_cancel₀ hq1_ne (huZ.trans hmul.symm)
      have halt : ∑ j ∈ Finset.range a, (-1 : ℤ) ^ j = 1 := by
        have hsum : ∀ r : ℕ, ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j = 1 := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
            rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
            have h1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
              rw [pow_succ, pow_mul]
              norm_num
            have h2 : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := by
              rw [pow_succ, h1]
              norm_num
            rw [h1, h2] <;> ring
        obtain ⟨r, hr⟩ := ha_odd
        rw [hr]
        exact hsum r
      have hdvd_sub : ((q - 1 : ℕ) : ℤ) ∣ (u : ℤ) - 1 := by
        have heq : (u : ℤ) - 1 =
            (∑ j ∈ Finset.range a, (-1 : ℤ) ^ j * (q : ℤ) ^ j) -
              ∑ j ∈ Finset.range a, (-1 : ℤ) ^ j :=
          congrArg₂ (· - ·) hu_eq halt.symm
        rw [heq, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro j _
        have h1 : (-1 : ℤ) ^ j * (q : ℤ) ^ j - (-1 : ℤ) ^ j =
            (-1 : ℤ) ^ j * ((q : ℤ) ^ j - 1 ^ j) := by simp; ring
        rw [h1]
        have hsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (q : ℤ) 1 j) _
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd_g : ((Nat.gcd u (q - 1) : ℕ) : ℤ) ∣ 1 := by
        have h1 : ((Nat.gcd u (q - 1) : ℕ) : ℤ) ∣ (u : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u (q - 1) : ℕ) : ℤ) ∣ ((q - 1 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u (q - 1) : ℕ) : ℤ) ∣ (u : ℤ) - 1 := dvd_trans h2 hdvd_sub
        have h4 : ((Nat.gcd u (q - 1) : ℕ) : ℤ) ∣ (u : ℤ) - ((u : ℤ) - 1) := dvd_sub h1 h3
        simpa using h4
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd_g))
    have ht1 : t = 1 := by
      have hdvd : t ∣ Nat.gcd u (q - 1) := Nat.dvd_gcd htu ht_dvd1
      rw [hcop_u.gcd_eq_one] at hdvd
      exact Nat.eq_one_of_dvd_one hdvd
    rw [ht, ht1, mul_one]
