import OMAStatements.S_mse_1697145

open OMA.S_mse_1697145

private lemma not_prime_of_small_dvd {p m : ℕ} (hp : 2 ≤ p) (hpm : p < m) (hdvd : p ∣ m) :
    ¬ m.Prime := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private lemma dvd_sierpinski (p per r j n : ℕ)
    (hp : p ∣ 140100870) (hper : 2 ^ per % p = 1) (hbase : (78557 * 2 ^ r + 1) % p = 0)
    (hn : n % per = r) :
    p ∣ coefficient j * 2 ^ n + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, coefficient]
  have h1 : (78557 + 140100870 * j) % p = 78557 % p := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hp, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod]
  have hpow : 2 ^ n % p = 2 ^ r % p := by
    have hdiv : n = per * (n / per) + r := by
      rw [← hn]
      exact (Nat.div_add_mod n per).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hper, one_pow, ← Nat.mul_mod, one_mul]
  rw [Nat.add_mod, Nat.mul_mod, h1, hpow, ← Nat.mul_mod, ← Nat.add_mod]
  exact hbase

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · exact ⟨39278 + 70050435 * j, by unfold coefficient; omega⟩
  · intro n
    have hbig : 73 < coefficient j * 2 ^ n + 1 := by
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      unfold coefficient
      nlinarith
    by_cases h2 : n % 2 = 0
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 3 2 0 j n (by decide) (by decide) (by decide) h2)
    by_cases h4 : n % 4 = 1
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 5 4 1 j n (by decide) (by decide) (by decide) h4)
    by_cases h12a : n % 12 = 7
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 7 3 1 j n (by decide) (by decide) (by decide) (by omega))
    by_cases h12b : n % 12 = 11
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 13 12 11 j n (by decide) (by decide) (by decide) h12b)
    have h36 : n % 36 = 3 ∨ n % 36 = 15 ∨ n % 36 = 27 := by omega
    rcases h36 with h | h | h
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 73 9 3 j n (by decide) (by decide) (by decide) (by omega))
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 19 18 15 j n (by decide) (by decide) (by decide) (by omega))
    · exact not_prime_of_small_dvd (by omega) (by omega)
        (dvd_sierpinski 37 36 27 j n (by decide) (by decide) (by decide) h)
