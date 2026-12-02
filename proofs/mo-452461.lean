import OMAStatements.S_mo_452461

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have h4 (a b c : ZMod 4) :
        b ^ 2 + a ^ 2 * b + c ^ 2 + 1 = 0 → -b = 3 ∨ a ^ 2 + b = 3 := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    have hmod : ((y : ZMod 4) ^ 2 + (x : ZMod 4) ^ 2 * (y : ZMod 4) +
        (z : ZMod 4) ^ 2 + 1) = 0 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_zero]
        using congrArg (fun a : ℤ => (a : ZMod 4)) h
    let u := -y
    let v := x ^ 2 + y
    have huv : u * v = z ^ 2 + 1 := by
      dsimp [u, v]
      linear_combination -h
    have huvsum : u + v = x ^ 2 := by dsimp [u, v]; ring
    have hzpos : 0 < z ^ 2 + 1 := by positivity
    have hu : 0 < u := by
      by_contra! hn
      have hv : 0 ≤ v := by linarith [sq_nonneg x]
      linarith [mul_nonpos_of_nonpos_of_nonneg hn hv]
    have hv : 0 < v := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos hu.le hn]
    have bad (d : ℤ) (hd : 0 < d) (hm : (d : ZMod 4) = 3)
        (hdvd : d ∣ z ^ 2 + 1) : False := by
      let n := d.toNat
      have hdcast : (n : ℤ) = d := Int.toNat_of_nonneg hd.le
      have hncast : (n : ZMod 4) = 3 := by rw [← Int.cast_natCast, hdcast, hm]
      have hnmod : n % 4 = 3 := by
        have hval := congrArg ZMod.val hncast
        simpa only [ZMod.val_natCast, ZMod.val_ofNat_of_lt (by decide : 3 < 4)] using hval
      have hj : jacobiSym (-1) n = -1 := by
        rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
          ZMod.χ₄_nat_three_mod_four hnmod]
      have hdvd' : (n : ℤ) ∣ z ^ 2 + 1 := hdcast.symm ▸ hdvd
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 + 1) n).2 hdvd'
      push_cast at hzero
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
      refine ⟨(z : ZMod n), ?_⟩
      push_cast
      linear_combination -hzero
    rcases h4 _ _ _ hmod with (hf | hf)
    · apply bad u hu (by simpa only [u, Int.cast_neg] using hf)
      exact ⟨v, huv.symm⟩
    · apply bad v hv (by simpa only [v, Int.cast_add, Int.cast_pow] using hf)
      exact ⟨u, huv.symm.trans (mul_comm _ _)⟩
  · exact ⟨3 / 2, -41 / 25, 1 / 50, by norm_num⟩
