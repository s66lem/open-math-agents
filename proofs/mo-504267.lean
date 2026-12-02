import OMAStatements.S_mo_504267
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  have crit (p : ℕ) (hp : p.Prime) :
      Irreducible (X ^ 2 + 1 : (ZMod p)[X]) ↔ p % 4 = 3 := by
    letI : Fact p.Prime := ⟨hp⟩
    have hh := X_pow_sub_C_irreducible_iff_of_prime (K := ZMod p) (a := -1) Nat.prime_two
    rw [map_neg, map_one, sub_neg_eq_add] at hh
    rw [hh, ← not_exists]
    have he : (∃ b : ZMod p, b ^ 2 = -1) ↔ IsSquare (-1 : ZMod p) := by
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨b, by simpa [pow_two] using hb.symm⟩
      · rintro ⟨b, hb⟩
        exact ⟨b, by simpa [pow_two] using hb.symm⟩
    rw [he, ZMod.exists_sq_eq_neg_one_iff, not_ne_iff]
  constructor
  · apply (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 1) (by norm_num) (by norm_num)).mono
    intro p hp
    have hm : p % 4 = 1 := hp.2
    exact ⟨hp.1, fun h => by have := (crit p hp.1).mp h; omega⟩
  · apply (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by norm_num) (by norm_num)).mono
    intro p hp
    exact ⟨hp.1, (crit p hp.1).mpr hp.2⟩
