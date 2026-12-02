import OMAStatements.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  constructor
  · rintro (hpr | ⟨a, b, ha, hb, rfl⟩)
    · exact Or.inl (by rw [hpr.minFac_eq, Nat.div_self (by omega)])
    · rcases hp.dvd_mul.mp hdvd with ha' | hb'
      · have heq : (a * b).minFac = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp ha'
        exact Or.inr (by rw [heq, Nat.mul_div_right b ha.pos]; exact hb)
      · have heq : (a * b).minFac = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp hb'
        exact Or.inr (by rw [heq, mul_comm, Nat.mul_div_right a hb.pos]; exact ha)
  · rintro (h1 | hq)
    · rw [h1, mul_one] at hmul
      exact Or.inl (hmul ▸ hp)
    · exact Or.inr ⟨n.minFac, n / n.minFac, hp, hq, hmul.symm⟩
