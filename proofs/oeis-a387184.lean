import OMAStatements.S_oeis_a387184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a387184.main := by
  have hpart1 : ∀ n m : ℕ, 1 < n → 1 < m → OMA.S_oeis_a387184.contains (n ^ 2 * m) := by
    intro n m hn hm
    have hd : 1 < n ^ 2 * m := by nlinarith
    have hmlt : m < n ^ 2 * m - 1 := by
      have hn2 : 2 ≤ n ^ 2 := by nlinarith
      have hle := Nat.mul_le_mul_right m hn2
      omega
    refine ⟨m - 1, m, n ^ 2 * m - 1, (m - 1).factorial * (n ^ 2 * m - 1).factorial * (n * m),
      by omega, by omega, hmlt, by omega, ?_⟩
    have hmfac : m.factorial = m * (m - 1).factorial := by
      cases m with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    have hdfac : (n ^ 2 * m).factorial = (n ^ 2 * m) * (n ^ 2 * m - 1).factorial := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ^ 2 * m ≠ 0 by omega)
      simp [hk, Nat.factorial_succ]
    rw [hmfac, hdfac]
    ring
  have hpart2 : ∀ p : ℕ, Nat.Prime p → Odd p → OMA.S_oeis_a387184.contains (p ^ 2) := by
    intro p hp hodd
    have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have hp2 := hp.two_le
      omega
    have hp2_ge : 9 ≤ p ^ 2 := by nlinarith
    refine ⟨3, 4, p ^ 2 - 1, 12 * (p ^ 2 - 1).factorial * p,
      by omega, by omega, by omega, by omega, ?_⟩
    have hdfac : (p ^ 2).factorial = p ^ 2 * (p ^ 2 - 1).factorial := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show p ^ 2 ≠ 0 by omega)
      simp [hk, Nat.factorial_succ]
    rw [hdfac]
    have h34 : (3 : ℕ).factorial * (4 : ℕ).factorial = 144 := by decide
    calc
      (3 : ℕ).factorial * (4 : ℕ).factorial * (p ^ 2 - 1).factorial * (p ^ 2 * (p ^ 2 - 1).factorial)
        = 144 * (p ^ 2 - 1).factorial * (p ^ 2 * (p ^ 2 - 1).factorial) := by rw [h34]
      _ = (12 * (p ^ 2 - 1).factorial * p) ^ 2 := by ring
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · intro d hd hnsq hd4
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨p, hp, hpdvd⟩
    rcases hpdvd with ⟨m, rfl⟩
    have hmpos : 0 < m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      simp at hd
    by_cases hm1 : m = 1
    · subst hm1
      simp only [mul_one] at hd4 ⊢
      have hp_ne2 : p ≠ 2 := by
        intro h2
        subst h2
        exact hd4 rfl
      have hodd : Odd p := hp.odd_of_ne_two hp_ne2
      simpa only [pow_two] using hpart2 p hp hodd
    · have hmgt1 : 1 < m := by omega
      have hpgt1 : 1 < p := hp.one_lt
      simpa [pow_two] using hpart1 p m hpgt1 hmgt1
  · rintro ⟨a, b, c, z, ha, hab, hbc, hc, heq⟩
    have ha1 : a = 1 := by omega
    have hb2 : b = 2 := by omega
    have hc3 : c = 3 := by omega
    subst ha1; subst hb2; subst hc3
    have h288 : (1 : ℕ).factorial * (2 : ℕ).factorial * (3 : ℕ).factorial * (4 : ℕ).factorial = 288 := by
      decide
    rw [h288] at heq
    have hz1 : z ≤ 16 ∨ 17 ≤ z := by omega
    rcases hz1 with hle | hge <;> nlinarith
