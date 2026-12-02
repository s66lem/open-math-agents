import OMAStatements.S_mo_72255

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  have hGamma : Real.Gamma (s : ℝ) = ((s - 1).factorial : ℝ) := by
    have h1 : (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
  unfold OMA.S_mo_72255.P
  rw [hGamma, Real.cos_eq_zero_iff]
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hiff_nat :
      (∃ k : ℤ, Real.pi / 2 * ((((s - 1).factorial : ℝ) + 1) / (s : ℝ)) =
        (2 * (k : ℝ) + 1) * Real.pi / 2) ↔
      ∃ k : ℕ, (s - 1).factorial + 1 = (2 * k + 1) * s := by
    constructor
    · rintro ⟨k, hk⟩
      have hdiv : (((s - 1).factorial : ℝ) + 1) / (s : ℝ) = 2 * (k : ℝ) + 1 := by
        have h1 : Real.pi / 2 ≠ 0 := by positivity
        have h2 : Real.pi / 2 * ((((s - 1).factorial : ℝ) + 1) / (s : ℝ)) =
            Real.pi / 2 * (2 * (k : ℝ) + 1) := by linarith
        exact mul_left_cancel₀ h1 h2
      have hmul : (((s - 1).factorial : ℝ) + 1) = (2 * (k : ℝ) + 1) * (s : ℝ) :=
        (div_eq_iff hsR).mp hdiv
      have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by
        have : (0 : ℝ) < (((s - 1).factorial : ℝ) + 1) / (s : ℝ) := by positivity
        linarith
      have hk0 : 0 ≤ k := by
        by_contra hlt
        push Not at hlt
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith
      refine ⟨k.toNat, ?_⟩
      have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      have heqR : (((s - 1).factorial + 1 : ℕ) : ℝ) = (((2 * k.toNat + 1) * s : ℕ) : ℝ) := by
        push_cast
        rw [hkcast]
        exact hmul
      exact_mod_cast heqR
    · rintro ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      have heqR : (((s - 1).factorial : ℝ) + 1) = (2 * ((k : ℤ) : ℝ) + 1) * (s : ℝ) := by
        exact_mod_cast hk
      rw [heqR, mul_div_cancel_right₀ _ hsR]
      ring
  rw [hiff_nat]
  constructor
  · rintro ⟨k, hk⟩
    by_contra hnp
    by_cases hs1 : s = 1
    · subst hs1
      simp at hk
    · have hs2 : 2 ≤ s := by omega
      let d := s.minFac
      have hd_dvd : d ∣ s := Nat.minFac_dvd s
      have hd_prime : d.Prime := Nat.minFac_prime (by omega)
      have hd_lt : d < s := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hd_prime))
      have hd_fac : d ∣ (s - 1).factorial := Nat.dvd_factorial hd_prime.pos (by omega)
      have hd_sum : d ∣ (s - 1).factorial + 1 := by
        rw [hk]
        exact dvd_mul_of_dvd_right hd_dvd _
      have hd_one : d ∣ 1 := (Nat.dvd_add_right hd_fac).mp hd_sum
      exact hd_prime.ne_one (Nat.eq_one_of_dvd_one hd_one)
  · intro hp
    haveI : Fact s.Prime := ⟨hp⟩
    have hwilson : (((s - 1).factorial : ℕ) : ZMod s) = -1 := ZMod.wilsons_lemma s
    have hdvd : s ∣ (s - 1).factorial + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hwilson, neg_add_cancel]
    obtain ⟨m, hm⟩ := hdvd
    by_cases hs2 : s = 2
    · subst hs2
      refine ⟨0, by norm_num⟩
    · have hs3 : 3 ≤ s := by have := hp.two_le; omega
      have h2fac : 2 ∣ (s - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      have hodd_prod : Odd (s * m) := by
        rw [← hm]
        obtain ⟨t, ht⟩ := h2fac
        exact ⟨t, by omega⟩
      have hodd_m : Odd m := (Nat.odd_mul.mp hodd_prod).2
      obtain ⟨k, rfl⟩ := hodd_m
      exact ⟨k, by linarith⟩
