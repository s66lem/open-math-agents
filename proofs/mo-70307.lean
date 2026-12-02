import OMAStatements.S_mo_70307
import Mathlib

open OMA.S_mo_70307

private lemma coprime_of_mod_eq {a b n : ℕ} (h : a % n = b % n)
    (hb : Nat.Coprime b n) : Nat.Coprime a n := by
  change Nat.gcd a n = 1
  change Nat.gcd b n = 1 at hb
  rw [Nat.gcd_comm a n, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm n b]
  exact hb

private lemma jac_nonempty (n : ℕ) (hn : 0 < n) :
    {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n}.Nonempty := by
  refine ⟨n, hn, fun a => ?_⟩
  let r := a % n
  by_cases hr : r = 0
  · refine ⟨1, le_rfl, hn, ?_⟩
    have hmod : (a + 1) % n = 1 % n := by
      rw [Nat.add_mod, show a % n = 0 from hr, zero_add, Nat.mod_mod]
    exact coprime_of_mod_eq hmod (Nat.coprime_one_left n)
  · refine ⟨n - r + 1, by omega, by omega, ?_⟩
    have hmod : (a + (n - r + 1)) % n = 1 % n := by
      have hrlt : r < n := Nat.mod_lt a hn
      have hsum : r + (n - r + 1) = n + 1 := by omega
      calc
        _ = (r + (n - r + 1)) % n := by
          conv_lhs => rw [Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, show r % n = a % n from Nat.mod_mod a n]
        _ = 1 % n := by rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    exact coprime_of_mod_eq hmod (Nat.coprime_one_left n)

theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hmem := Nat.sInf_mem (jac_nonempty n hn)
    exact Nat.sInf_le ⟨hmem.1, fun s => hmem.2 (s ^ 2)⟩
  · apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega, fun a => ?_⟩
      have hfin : ∀ r : Fin 42, ∃ i : Fin 6, Nat.Coprime (r.val + (i.val + 1)) 42 := by decide
      obtain ⟨i, hi⟩ := hfin ⟨a % 42, Nat.mod_lt a (by omega)⟩
      refine ⟨i.val + 1, by omega, by omega, ?_⟩
      have hmod : (a + (i.val + 1)) % 42 = (a % 42 + (i.val + 1)) % 42 := by
        conv_lhs => rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      exact coprime_of_mod_eq hmod hi
    · apply le_csInf (jac_nonempty 42 (by omega))
      rintro m ⟨_, hm⟩
      obtain ⟨i, hi1, him, hcop⟩ := hm 31
      by_contra hlt
      have hi_le : i ≤ 5 := by omega
      interval_cases i <;> exact absurd hcop (by decide)
  · apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega, fun s => ?_⟩
      have hfin : ∀ r : Fin 42, ∃ i : Fin 4, Nat.Coprime (r.val ^ 2 + (i.val + 1)) 42 := by decide
      obtain ⟨i, hi⟩ := hfin ⟨s % 42, Nat.mod_lt s (by omega)⟩
      refine ⟨i.val + 1, by omega, by omega, ?_⟩
      have hmod : (s ^ 2 + (i.val + 1)) % 42 = ((s % 42) ^ 2 + (i.val + 1)) % 42 := by
        conv_lhs =>
          rw [Nat.add_mod]
          arg 1
          arg 1
          rw [Nat.pow_mod]
        conv_rhs => rw [Nat.add_mod]
      exact coprime_of_mod_eq hmod hi
    · apply le_csInf
      · have hmem := Nat.sInf_mem (jac_nonempty 42 (by omega))
        exact ⟨_, hmem.1, fun s => hmem.2 (s ^ 2)⟩
      rintro m ⟨_, hm⟩
      obtain ⟨i, hi1, him, hcop⟩ := hm 1
      by_contra hlt
      have hi_le : i ≤ 3 := by omega
      interval_cases i <;> exact absurd hcop (by decide)
