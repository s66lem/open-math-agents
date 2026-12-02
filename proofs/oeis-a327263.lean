import OMAStatements.S_oeis_a327263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a327263.main := by
  intro x hx2 hxeven
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = 2 * k := ⟨x / 2, by omega⟩
  have hk2 : 2 ≤ k := by omega
  constructor
  · intro hrow
    have hno : ¬ ∃ a b, 1 < a ∧ 1 < b ∧ OMA.S_oeis_a327263.U 3 a b = 2 * k := hrow.2
    have hmod : k % 3 = 2 := by
      by_contra hne
      have hcases : k % 3 = 0 ∨ k % 3 = 1 := by omega
      rcases hcases with h0 | h1
      · apply hno
        refine ⟨2 * (k / 3), 2, by omega, by omega, ?_⟩
        unfold OMA.S_oeis_a327263.U OMA.S_oeis_a327263.offset
        have h1' : 2 * (k / 3) % 2 = 0 := by omega
        have h2' : (2 : ℕ) % 2 = 0 := by omega
        simp only [h1', h2', ↓reduceIte]
        omega
      · apply hno
        refine ⟨2, 2 * (k / 3) + 1, by omega, by omega, ?_⟩
        unfold OMA.S_oeis_a327263.U OMA.S_oeis_a327263.offset
        have h1' : (2 : ℕ) % 2 = 0 := by omega
        have h2' : (2 * (k / 3) + 1) % 2 ≠ 0 := by omega
        simp only [h1', h2', ↓reduceIte]
        omega
    refine ⟨by omega, 2, k, Nat.prime_two, ?_, rfl⟩
    by_contra hknotprime
    have hnotdiv3 : ¬ (3 ∣ k) := by
      intro h3
      have := Nat.mod_eq_zero_of_dvd h3
      omega
    have hno_div1 : ∀ d : ℕ, d ∣ k → d > 1 → d % 3 ≠ 1 := by
      intro d hd hd1 hdmod
      rcases hd with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm
        omega
      apply hno
      refine ⟨2 * m, 2 * (d / 3) + 1, by omega, by omega, ?_⟩
      unfold OMA.S_oeis_a327263.U OMA.S_oeis_a327263.offset
      have h1' : (2 * m) % 2 = 0 := by omega
      have h2' : (2 * (d / 3) + 1) % 2 ≠ 0 := by omega
      simp only [h1', h2', ↓reduceIte]
      have hdiv1 : (2 * m) / 2 = m := by omega
      have hdiv2 : (2 * (d / 3) + 1) / 2 = d / 3 := by omega
      rw [hdiv1, hdiv2]
      have hd_eq : 3 * (d / 3) + 1 = d := by omega
      nlinarith
    -- Since k ≥ 2 is not prime, k = p * q with p prime and q > 1
    let p : ℕ := Nat.minFac k
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    rcases hpk with ⟨q, hkq⟩
    have hq1 : 1 < q := by
      by_contra hqle
      have hqeq : q = 1 := by
        have hq0 : q ≠ 0 := by
          rintro rfl
          simp at hkq
          omega
        omega
      rw [hqeq, mul_one] at hkq
      rw [hkq] at hknotprime
      exact hknotprime hp
    have hp_mod : p % 3 = 2 := by
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        apply hnotdiv3
        exact dvd_trans (Nat.dvd_of_mod_eq_zero h0) ⟨q, hkq⟩
      have hp1 : p % 3 ≠ 1 := hno_div1 p ⟨q, hkq⟩ hp.one_lt
      omega
    have hq_mod : q % 3 = 1 := by
      have hmul : (p * q) % 3 = 2 := by rw [← hkq]; exact hmod
      rw [Nat.mul_mod, hp_mod] at hmul
      omega
    exact hno_div1 q ⟨p, by rw [hkq, mul_comm]⟩ hq1 hq_mod
  · rintro ⟨hmod6, p, q, hp, hq, heq⟩
    have hk_prime : Nat.Prime k := by
      have h2dvd : 2 ∣ p * q := ⟨k, heq.symm⟩
      rcases (Nat.prime_two.dvd_mul.mp h2dvd) with h2p | h2q
      · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
        subst hp2
        have hkq : k = q := by omega
        rwa [hkq]
      · have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
        subst hq2
        have hkp : k = p := by omega
        rwa [hkp]
    refine ⟨by omega, ?_⟩
    rintro ⟨a, b, ha, hb, hU⟩
    unfold OMA.S_oeis_a327263.U OMA.S_oeis_a327263.offset at hU
    by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
    · simp only [hae, hbe, ↓reduceIte] at hU
      have hdvd : 6 ∣ 2 * k := ⟨(a / 2) * (b / 2), by
        calc 2 * k = 6 * (a / 2) * (b / 2) := by simpa only [add_zero] using hU.symm
             _ = _ := by ring⟩
      have := Nat.mod_eq_zero_of_dvd hdvd
      omega
    · simp only [hae, hbe, ↓reduceIte] at hU
      have hm1 : 1 ≤ a / 2 := by omega
      have hn1 : 1 ≤ b / 2 := by omega
      have ha_eq : a = 2 * (a / 2) := by omega
      have hprod : k = (a / 2) * (3 * (b / 2) + 1) := by nlinarith
      have hdvd : 3 * (b / 2) + 1 ∣ k := ⟨a / 2, by rw [hprod, mul_comm]⟩
      rcases (Nat.dvd_prime hk_prime).mp hdvd with h1 | h2
      · omega
      · omega
    · simp only [hae, hbe, ↓reduceIte] at hU
      have hm1 : 1 ≤ a / 2 := by omega
      have hn1 : 1 ≤ b / 2 := by omega
      have hb_eq : b = 2 * (b / 2) := by omega
      have hprod : k = (b / 2) * (3 * (a / 2) + 1) := by nlinarith
      have hdvd : 3 * (a / 2) + 1 ∣ k := ⟨b / 2, by rw [hprod, mul_comm]⟩
      rcases (Nat.dvd_prime hk_prime).mp hdvd with h1 | h2
      · omega
      · omega
    · simp only [hae, hbe, ↓reduceIte] at hU
      have hodd : a + b - 1 = 2 * (a / 2 + b / 2) + 1 := by omega
      rw [hodd, show 2 * 3 * (a / 2) * (b / 2) = 2 * (3 * (a / 2) * (b / 2)) by ring] at hU
      omega
