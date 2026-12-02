import OMAStatements.S_oeis_a010051

open OMA.S_oeis_a010051

private lemma H_mod (n : ℕ) (hn : 1 ≤ n) : H n ≡ (n - 1).factorial [MOD n] := by
  unfold H
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have hdiv : n.factorial / n = (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  rw [hdiv]
  have hzero : (∑ k ∈ Finset.Icc 1 (n - 1), n.factorial / k) ≡ 0 [MOD n] := by
    rw [Nat.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hk_dvd : k ∣ (n - 1).factorial := Nat.dvd_factorial hk.1 hk.2
    obtain ⟨m, hm⟩ := hk_dvd
    have hfact : n.factorial = k * (n * m) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.factorial_succ]
      change (r.factorial : ℕ) = k * m at hm
      rw [hm]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hfact, Nat.mul_div_right _ hk.1]
    exact dvd_mul_right n m
  simpa using Nat.ModEq.add_left (n - 1).factorial hzero

private lemma H_succ_mod (n : ℕ) (hn : 1 ≤ n) : H (n + 1) ≡ (n - 1).factorial [MOD n] := by
  unfold H
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hlast : (n + 1).factorial / (n + 1) = n.factorial := by
    rw [Nat.factorial_succ, Nat.mul_div_right _ (by omega)]
  rw [hlast]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (n + 1).factorial / k = (n + 1) * H n := by
    rw [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hk_dvd : k ∣ n.factorial := Nat.dvd_factorial hk.1 hk.2
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ hk_dvd]
  rw [hsum]
  have h1 : n.factorial ≡ 0 [MOD n] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial hn le_rfl)
  have h2 : n + 1 ≡ 1 [MOD n] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  have h3 : (n + 1) * H n ≡ 1 * (n - 1).factorial [MOD n] := h2.mul (H_mod n hn)
  simpa using h1.add h3

private lemma composite_dvd_pred_factorial (n : ℕ) (hn : 4 < n) (hcomp : ¬ n.Prime) :
    n ∣ (n - 1).factorial := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hq⟩ := hpdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := by
    by_contra h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · simp only [mul_one] at hq
      exact hcomp (hq ▸ hp)
  have hpq : p ≤ q := by
    by_contra hlt
    push Not at hlt
    have hq_dvd : q ∣ n := ⟨p, by rw [hq, mul_comm]⟩
    have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd q).trans hq_dvd)
    have : q.minFac ≤ q := Nat.minFac_le (by omega)
    omega
  by_cases heq : p = q
  · subst q
    have hp3 : 3 ≤ p := by
      by_contra h
      have : p = 2 := by omega
      have hn4 : n = 4 := by simpa [this] using hq
      omega
    have h2p : 2 * p ≤ n - 1 := by
      have hp' := Nat.mul_le_mul_right p hp3
      omega
    have h1 : p ∣ (2 * p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : p * p ∣ (2 * p).factorial := by
      have hfac : (2 * p).factorial = (2 * p) * (2 * p - 1).factorial := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * p ≠ 0)
        rw [hm, Nat.factorial_succ]
        simp
      rw [hfac]
      obtain ⟨r, hr⟩ := h1
      exact ⟨2 * r, by rw [hr]; ring⟩
    calc
      n ∣ p * p := dvd_of_eq hq
      _ ∣ _ := h2.trans (Nat.factorial_dvd_factorial h2p)
  · have hplt : p ≤ q - 1 := by omega
    have h1 : p ∣ (q - 1).factorial := Nat.dvd_factorial (by omega) hplt
    have h2 : p * q ∣ q.factorial := by
      have hfac : q.factorial = q * (q - 1).factorial := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        rw [hm, Nat.factorial_succ]
        simp
      rw [hfac]
      obtain ⟨r, hr⟩ := h1
      exact ⟨r, by rw [hr]; ring⟩
    have hqn : q ≤ n - 1 := by
      have hp' := Nat.mul_le_mul_right q hp2
      omega
    calc
      n ∣ p * q := dvd_of_eq hq
      _ ∣ _ := h2.trans (Nat.factorial_dvd_factorial hqn)

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  have hprod : H n * H (n + 1) ≡ (n - 1).factorial * (n - 1).factorial [MOD n] :=
    (H_mod n hn).mul (H_succ_mod n hn)
  rw [Nat.ModEq] at hprod
  rw [hprod]
  by_cases hp : n.Prime
  · simp only [a, hp, ↓reduceIte]
    haveI : Fact n.Prime := ⟨hp⟩
    have hw : (((n - 1).factorial : ℕ) : ZMod n) = -1 := ZMod.wilsons_lemma n
    have hsq : ((((n - 1).factorial * (n - 1).factorial : ℕ) : ZMod n)) = 1 := by
      push_cast
      rw [hw]
      ring
    have hmod : (n - 1).factorial * (n - 1).factorial ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hsq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hmod.symm
  · simp only [a, hp, ↓reduceIte]
    by_cases h1 : n = 1
    · subst h1; decide
    by_cases h4 : n = 4
    · subst h4; decide
    have hn4 : 4 < n := by
      by_contra hle
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> exact hp (by decide)
    have hdvd : n ∣ (n - 1).factorial * (n - 1).factorial :=
      (composite_dvd_pred_factorial n hn4 hp).mul_right _
    exact (Nat.mod_eq_zero_of_dvd hdvd).symm
