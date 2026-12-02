import OMAStatements.S_mo_452076

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  unfold OMA.S_mo_452076.H OMA.S_mo_452076.a
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_div]
  have h1 :
      ∑ d ∈ n.divisors, ∑ i ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius d : ℚ) * ((1 : ℚ) / (i : ℚ)) =
      ∑ p ∈ (n.divisors.sigma fun d => Finset.Icc 1 (n / d)),
        (ArithmeticFunction.moebius p.1 : ℚ) / (p.2 : ℚ) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p _ => by ring
  have h2 :
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ (Nat.gcd n k).divisors,
        ((d : ℚ) * (ArithmeticFunction.moebius d : ℚ)) / (k : ℚ) =
      ∑ q ∈ ((Finset.Icc 1 n).sigma fun k => (Nat.gcd n k).divisors),
        ((q.2 : ℚ) * (ArithmeticFunction.moebius q.2 : ℚ)) / (q.1 : ℚ) := by
    rw [Finset.sum_sigma']
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, i⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    obtain ⟨hd, hi⟩ := hp
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_Icc] at hi
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd.1 ⟨i, rfl⟩, ?_⟩⟩
    · calc d * i ≤ d * (n / d) := Nat.mul_le_mul_left d hi.2
      _ ≤ n := Nat.mul_div_le n d
    · exact (Nat.gcd_pos_of_pos_left (d * i) (by omega)).ne'
  · rintro ⟨k, d⟩ hq
    rw [Finset.mem_sigma] at hq ⊢
    obtain ⟨hk, hd⟩ := hq
    rw [Finset.mem_Icc] at hk
    rw [Nat.mem_divisors] at hd
    have hdn : d ∣ n := hd.1.trans (Nat.gcd_dvd_left n k)
    have hdk : d ∣ k := hd.1.trans (Nat.gcd_dvd_right n k)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    refine ⟨Nat.mem_divisors.mpr ⟨hdn, by omega⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd_pos
    · exact Nat.div_le_div_right hk.2
  · rintro ⟨d, i⟩ hp
    rw [Finset.mem_sigma] at hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hp.1).1 (by omega)
    ext <;> simp [Nat.mul_div_cancel_left i hd_pos]
  · rintro ⟨k, d⟩ hq
    rw [Finset.mem_sigma] at hq
    have hdk : d ∣ k := (Nat.mem_divisors.mp hq.2).1.trans (Nat.gcd_dvd_right n k)
    ext <;> simp [Nat.mul_div_cancel' hdk]
  · rintro ⟨d, i⟩ hp
    rw [Finset.mem_sigma] at hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hp.1).1 (by omega)
    have hi_pos : 0 < i := (Finset.mem_Icc.mp hp.2).1
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast hi_pos.ne'
    push_cast
    field_simp [hd0, hi0]
