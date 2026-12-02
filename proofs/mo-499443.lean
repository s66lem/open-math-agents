import OMAStatements.S_mo_499443

open OMA.S_mo_499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  classical
  have hneg : ∀ r : R, deg (-r) = deg r := by
    intro r
    have hnil : IsNilpotent (-r) ↔ IsNilpotent r := by
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [neg_pow] at hn
        rcases neg_one_pow_eq_or R n with h1 | h1
        · rwa [h1, one_mul] at hn
        · rw [h1, neg_one_mul, neg_eq_zero] at hn
          exact hn
      · rintro ⟨n, hn⟩
        exact ⟨n, by rw [neg_pow, hn, mul_zero]⟩
    have hcls : nilpotencyClass (-r) = nilpotencyClass r := by
      have hpow : ∀ n : ℕ, (-r) ^ n = 0 ↔ r ^ n = 0 := by
        intro n
        rw [neg_pow]
        rcases neg_one_pow_eq_or R n with h1 | h1
        · simp [h1]
        · simp [h1]
      simp only [nilpotencyClass, hpow]
    simp only [deg, hnil, hcls]
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · constructor
    · intro h
      simp only [de, deg] at h
      by_cases hnil : IsNilpotent (x - y)
      · rw [if_pos hnil] at h
        have hle : nilpotencyClass (x - y) ≤ 1 := by
          have : ((nilpotencyClass (x - y) - 1 : ℕ) : ℕ∞) = 0 := by
            simpa using h
          have h0 : nilpotencyClass (x - y) - 1 = 0 := by exact_mod_cast this
          omega
        have hpow : (x - y) ^ nilpotencyClass (x - y) = 0 := pow_nilpotencyClass hnil
        have h1 : (x - y) ^ 1 = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · rw [h0, pow_zero] at hpow
            have : x - y = (x - y) * 1 := (mul_one _).symm
            rw [this, hpow, mul_zero, pow_one]
          · rwa [h1] at hpow
        rw [pow_one] at h1
        exact sub_eq_zero.mp h1
      · rw [if_neg hnil] at h
        simp at h
    · rintro rfl
      simp only [de, deg, sub_self, IsNilpotent.zero, ite_true]
      have hle : nilpotencyClass (0 : R) ≤ 1 := by
        exact Nat.sInf_le (s := {k : ℕ | (0 : R) ^ k = 0}) (by simp)
      have hsub : nilpotencyClass (0 : R) - 1 = 0 := by omega
      exact_mod_cast hsub
  · simp only [de]
    rw [← neg_sub x y, hneg]
  · simp only [de, deg]
    by_cases hxy : IsNilpotent (x - y)
    · by_cases hyz : IsNilpotent (y - z)
      · rw [if_pos hxy, if_pos hyz]
        set m := nilpotencyClass (x - y)
        set n := nilpotencyClass (y - z)
        by_cases hm : m = 0
        · have h10 : (1 : R) = 0 := by
            have h := pow_nilpotencyClass hxy
            change (x - y) ^ m = 0 at h
            rwa [hm, pow_zero] at h
          have hxz : x - z = 0 := by
            calc x - z = (x - z) * 1 := (mul_one _).symm
              _ = (x - z) * 0 := by rw [h10]
              _ = 0 := mul_zero _
          have hsub : x = z := sub_eq_zero.mp hxz
          subst hsub
          simp only [sub_self, IsNilpotent.zero, ite_true]
          have h0 : ((nilpotencyClass (0 : R) : ℕ∞) - 1) = 0 := by
            haveI := subsingleton_of_zero_eq_one h10.symm
            simp
          rw [h0]
          exact zero_le
        · by_cases hn : n = 0
          · have h10 : (1 : R) = 0 := by
              have h := pow_nilpotencyClass hyz
              change (y - z) ^ n = 0 at h
              rwa [hn, pow_zero] at h
            have hxz : x - z = 0 := by
              calc x - z = (x - z) * 1 := (mul_one _).symm
                _ = (x - z) * 0 := by rw [h10]
                _ = 0 := mul_zero _
            have hsub : x = z := sub_eq_zero.mp hxz
            subst hsub
            simp only [sub_self, IsNilpotent.zero, ite_true]
            have h0 : ((nilpotencyClass (0 : R) : ℕ∞) - 1) = 0 := by
              haveI := subsingleton_of_zero_eq_one h10.symm
              simp
            rw [h0]
            exact zero_le
          · have hpow : (x - z) ^ (m + n - 1) = 0 := by
              have hsplit : x - z = (x - y) + (y - z) := by ring
              rw [hsplit, add_pow]
              refine Finset.sum_eq_zero fun k hk => ?_
              rw [Finset.mem_range] at hk
              by_cases hkm : m ≤ k
              · have hkpow : (x - y) ^ k = 0 :=
                  pow_eq_zero_of_le hkm (pow_nilpotencyClass hxy)
                rw [hkpow, zero_mul, zero_mul]
              · have hkn : n ≤ m + n - 1 - k := by omega
                have hkpow : (y - z) ^ (m + n - 1 - k) = 0 :=
                  pow_eq_zero_of_le hkn (pow_nilpotencyClass hyz)
                rw [hkpow, mul_zero, zero_mul]
            have hxz : IsNilpotent (x - z) := ⟨m + n - 1, hpow⟩
            rw [if_pos hxz]
            have hle : nilpotencyClass (x - z) ≤ m + n - 1 :=
              Nat.sInf_le (s := {k : ℕ | (x - z) ^ k = 0}) hpow
            have hnat : nilpotencyClass (x - z) - 1 ≤ (m - 1) + (n - 1) := by omega
            exact_mod_cast hnat
      · rw [if_neg hyz]
        simp
    · rw [if_neg hxy]
      simp
