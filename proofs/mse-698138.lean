import OMAStatements.S_mse_698138

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨a, b, ha, hb, hform⟩
    have hnot_prime : ∀ u v : ℤ, 2 ≤ u → 2 ≤ v → ¬ Prime (u * v) := by
      intro u v hu hv hpr
      rcases hpr.irreducible.isUnit_or_isUnit rfl with hiu | hiv
      · rw [Int.isUnit_iff] at hiu; omega
      · rw [Int.isUnit_iff] at hiv; omega
    rcases hform with rfl | rfl | rfl | rfl
    · exact hnot_prime (6 * a + 1) (6 * b + 1) (by omega) (by omega)
        (by convert hp2 using 1; ring)
    · exact hnot_prime (6 * a - 1) (6 * b - 1) (by omega) (by omega)
        (by convert hp2 using 1; ring)
    · exact hnot_prime (6 * a - 1) (6 * b + 1) (by omega) (by omega)
        (by convert hp1 using 1; ring)
    · exact hnot_prime (6 * a + 1) (6 * b - 1) (by omega) (by omega)
        (by convert hp1 using 1; ring)
  · intro hnot
    by_contra hnp
    have hfactor : ∀ n : ℤ, 2 ≤ n → ¬ Prime n → ∃ d e : ℤ, 2 ≤ d ∧ 2 ≤ e ∧ n = d * e := by
      intro n hn hpr
      have hnat : ¬ Nat.Prime n.natAbs := fun hp => hpr (Int.prime_iff_natAbs_prime.mpr hp)
      have hge2 : 2 ≤ n.natAbs := by omega
      rcases Nat.exists_dvd_of_not_prime2 hge2 hnat with ⟨d, hdvd, hd1, hdlt⟩
      rcases hdvd with ⟨e, he⟩
      refine ⟨(d : ℤ), (e : ℤ), by omega, ?_, ?_⟩
      · have : 2 ≤ e := by nlinarith
        omega
      · have hn_eq : n = (n.natAbs : ℤ) := by omega
        rw [hn_eq, he]
        push_cast
        rfl
    have hdecomp : ∀ d : ℤ, 2 ≤ d → d % 6 = 1 ∨ d % 6 = 5 →
        ∃ a : ℤ, 0 < a ∧ (d = 6 * a + 1 ∨ d = 6 * a - 1) := by
      intro d hd hmod
      rcases hmod with h1 | h5
      · exact ⟨d / 6, by omega, Or.inl (by omega)⟩
      · exact ⟨(d + 1) / 6, by omega, Or.inr (by omega)⟩
    have hcop6 : ∀ d e : ℤ, 2 ≤ d → 2 ≤ e → (d * e) % 6 = 1 ∨ (d * e) % 6 = 5 →
        (d % 6 = 1 ∨ d % 6 = 5) ∧ (e % 6 = 1 ∨ e % 6 = 5) := by
      intro d e _ _ hde
      have hm : (d * e) % 6 = ((d % 6) * (e % 6)) % 6 := Int.mul_emod d e 6
      have hd0 : 0 ≤ d % 6 := Int.emod_nonneg d (by omega)
      have hd6 : d % 6 < 6 := Int.emod_lt_of_pos d (by omega)
      have he0 : 0 ≤ e % 6 := Int.emod_nonneg e (by omega)
      have he6 : e % 6 < 6 := Int.emod_lt_of_pos e (by omega)
      rw [hm] at hde
      set r1 := d % 6
      set r2 := e % 6
      interval_cases r1 <;> interval_cases r2 <;> norm_num at hde <;> omega
    apply hnot
    by_cases hp1 : Prime (6 * k - 1)
    · have hp2 : ¬ Prime (6 * k + 1) := fun h => hnp ⟨hp1, h⟩
      rcases hfactor (6 * k + 1) (by omega) hp2 with ⟨d, e, hd, he, hmul⟩
      have hde : (d * e) % 6 = 1 ∨ (d * e) % 6 = 5 := Or.inl (by omega)
      rcases hcop6 d e hd he hde with ⟨hdm, hem⟩
      rcases hdecomp d hd hdm with ⟨a, ha, hda | hda⟩ <;>
        rcases hdecomp e he hem with ⟨b, hb, heb | heb⟩
      · exact ⟨a, b, ha, hb, Or.inl (by nlinarith)⟩
      · exfalso
        have heq : 6 * k + 1 = (6 * a + 1) * (6 * b - 1) := by rw [← hda, ← heb]; omega
        have hmod := congrArg (fun z : ℤ => z % 6) heq
        conv at hmod => rhs; rw [Int.mul_emod]
        have hma : (6 * a + 1) % 6 = 1 := by omega
        have hmb : (6 * b - 1) % 6 = 5 := by omega
        have hmk : (6 * k + 1) % 6 = 1 := by omega
        rw [hma, hmb, hmk] at hmod
        norm_num at hmod
      · exfalso
        have heq : 6 * k + 1 = (6 * a - 1) * (6 * b + 1) := by rw [← hda, ← heb]; omega
        have hmod := congrArg (fun z : ℤ => z % 6) heq
        conv at hmod => rhs; rw [Int.mul_emod]
        have hma : (6 * a - 1) % 6 = 5 := by omega
        have hmb : (6 * b + 1) % 6 = 1 := by omega
        have hmk : (6 * k + 1) % 6 = 1 := by omega
        rw [hma, hmb, hmk] at hmod
        norm_num at hmod
      · exact ⟨a, b, ha, hb, Or.inr (Or.inl (by nlinarith))⟩
    · rcases hfactor (6 * k - 1) (by omega) hp1 with ⟨d, e, hd, he, hmul⟩
      have hde : (d * e) % 6 = 1 ∨ (d * e) % 6 = 5 := Or.inr (by omega)
      rcases hcop6 d e hd he hde with ⟨hdm, hem⟩
      rcases hdecomp d hd hdm with ⟨a, ha, hda | hda⟩ <;>
        rcases hdecomp e he hem with ⟨b, hb, heb | heb⟩
      · exfalso
        have heq : 6 * k - 1 = (6 * a + 1) * (6 * b + 1) := by rw [← hda, ← heb]; omega
        have hmod := congrArg (fun z : ℤ => z % 6) heq
        conv at hmod => rhs; rw [Int.mul_emod]
        have hma : (6 * a + 1) % 6 = 1 := by omega
        have hmb : (6 * b + 1) % 6 = 1 := by omega
        have hmk : (6 * k - 1) % 6 = 5 := by omega
        rw [hma, hmb, hmk] at hmod
        norm_num at hmod
      · exact ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inr (by nlinarith)))⟩
      · exact ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inl (by nlinarith)))⟩
      · exfalso
        have heq : 6 * k - 1 = (6 * a - 1) * (6 * b - 1) := by rw [← hda, ← heb]; omega
        have hmod := congrArg (fun z : ℤ => z % 6) heq
        conv at hmod => rhs; rw [Int.mul_emod]
        have hma : (6 * a - 1) % 6 = 5 := by omega
        have hmb : (6 * b - 1) % 6 = 5 := by omega
        have hmk : (6 * k - 1) % 6 = 5 := by omega
        rw [hma, hmb, hmk] at hmod
        norm_num at hmod
