import OMAStatements.S_oeis_a280738
import Mathlib

open OMA.S_oeis_a280738

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280738.main) := by
  rintro ⟨s, hpair, _, _, htriple⟩
  have hsf1 : Squarefree (1 : ℕ) := by simp
  have hsf2 : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
  have hsf6 : Squarefree (6 : ℕ) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
    have hp2 := hp.two_le
    have he : p = 2 := by
      by_contra hn
      have hp3 : 3 ≤ p := by omega
      nlinarith
    subst p
    norm_num at hd
  obtain ⟨n, hn, h₂, h₆, _⟩ := htriple 2 6 1 hsf2 hsf6 hsf1
    (by decide) (by decide) (by decide) 1
  have hf (m : ℕ) (hm : 2 ∣ term s (m + 1)) : 2 ∣ s m ∧ 2 ∣ s (m + 1) := by
    change 2 ∣ ∏ p ∈ (Nat.gcd (s m) (s (m + 1))).primeFactors, p at hm
    rcases (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hm with ⟨p, hp, hd⟩
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors hp)).mp hd
    subst p
    exact Nat.dvd_gcd_iff.mp (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hleft := hf m (h₂.symm ▸ (by decide : 2 ∣ 2))
  have hright := hf (m + 1) (h₆.symm ▸ (by decide : 2 ∣ 6))
  exact ((hpair.2.2.2 2 m Nat.prime_two hleft.2).mp hleft.1) hright.2
