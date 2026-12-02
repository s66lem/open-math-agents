import OMAStatements.S_mo_419970

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := p ^ k) (a := (1 : ZMod (p ^ k))) isUnit_one n
  have hmeq : Nat.ModEq (p ^ k) q 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hqmod
  exact ⟨q, hqp, hqgt, hmeq⟩
