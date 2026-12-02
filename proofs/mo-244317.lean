import OMAStatements.S_mo_244317

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp hp8 hodd a hay
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 => exact ⟨0, by simp⟩
    | 1 => exact ⟨1, by simp⟩
    | 2 => exact (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
    | n + 3 =>
      by_cases hprime : (n + 3).Prime
      · by_cases haz : (((n + 3 : ℕ) : ZMod p)) = 0
        · rw [haz]
          exact ⟨0, by simp⟩
        · haveI : Fact (n + 3).Prime := ⟨hprime⟩
          have ha2 : n + 3 ≠ 2 := by omega
          have hrec := legendreSym.quadratic_reciprocity_one_mod_four
            (p := p) (q := n + 3) (by omega) ha2
          have hmod : p % (n + 3) = 1 := hodd (n + 3) hprime ha2 hay
          have hpz : (p : ZMod (n + 3)) = 1 := by
            rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
            show p % (n + 3) = 1 % (n + 3)
            rw [hmod, Nat.mod_eq_of_lt (by omega)]
          have hleg : legendreSym p ((n + 3 : ℕ) : ℤ) = 1 := by
            rw [← hrec]
            have hcast : ((p : ℤ) : ZMod (n + 3)) = (1 : ZMod (n + 3)) := by
              simpa using hpz
            unfold legendreSym
            rw [hcast, map_one]
          have hsq : IsSquare (((n + 3 : ℤ) : ZMod p)) :=
            (legendreSym.eq_one_iff p (by simpa using haz)).mp hleg
          simpa using hsq
      · let d := (n + 3).minFac
        have hd_prime : d.Prime := Nat.minFac_prime (by omega)
        have hd_dvd : d ∣ n + 3 := Nat.minFac_dvd (n + 3)
        have hd_lt : d < n + 3 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd)
          (fun heq => hprime (heq ▸ hd_prime))
        have hq_lt : (n + 3) / d < n + 3 := Nat.div_lt_self (by omega) hd_prime.one_lt
        have hmul : d * ((n + 3) / d) = n + 3 := Nat.mul_div_cancel' hd_dvd
        have h1 : IsSquare ((d : ℕ) : ZMod p) := ih d hd_lt (lt_trans hd_lt hay)
        have h2 : IsSquare ((((n + 3) / d : ℕ) : ZMod p)) := ih _ hq_lt (lt_trans hq_lt hay)
        rw [← hmul, Nat.cast_mul]
        exact h1.mul h2
