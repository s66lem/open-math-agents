import OMAStatements.S_oeis_a388269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  constructor
  · intro k hk hodd
    rcases hk with ⟨hkpos, hdvd⟩
    refine ⟨hodd, ?_⟩
    let q : ℚ := (ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)
    have hqnonneg : 0 ≤ q := by positivity
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hqnonneg
    have hnum_eq : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hnum_nonneg).symm
    have hcross_q : (q.num : ℚ) * (k : ℚ) = (ArithmeticFunction.sigma 1 k : ℚ) * (q.den : ℚ) := by
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      have h := q.num_div_den
      dsimp only [q] at h
      field_simp [hden_ne, hk_ne] at h
      linarith
    have hcross : q.num.natAbs * k = ArithmeticFunction.sigma 1 k * q.den := by
      have h1 : ((q.num.natAbs * k : ℕ) : ℚ) = ((ArithmeticFunction.sigma 1 k * q.den : ℕ) : ℚ) := by
        push_cast
        have hcast : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
          simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnum_eq
        exact (congrArg (fun z : ℚ => z * k) hcast).symm.trans hcross_q
      exact_mod_cast h1
    rcases hdvd with ⟨c, hc⟩
    have hmul : q.num.natAbs * c * k = k.divisors.card * q.den * k := by
      calc
        q.num.natAbs * c * k = (q.num.natAbs * k) * c := by ring
        _ = (ArithmeticFunction.sigma 1 k * q.den) * c := by rw [hcross]
        _ = (ArithmeticFunction.sigma 1 k * c) * q.den := by ring
        _ = (k * k.divisors.card) * q.den := by rw [← hc]
        _ = k.divisors.card * q.den * k := by ring
    have hcancel : q.num.natAbs * c = k.divisors.card * q.den :=
      Nat.eq_of_mul_eq_mul_right hkpos hmul
    have hdvd_prod : q.num.natAbs ∣ k.divisors.card * q.den := ⟨c, hcancel.symm⟩
    have hdvd_tau : q.num.natAbs ∣ k.divisors.card :=
      q.reduced.dvd_of_dvd_mul_right hdvd_prod
    have htau_pos : 0 < k.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hkpos.ne'⟩
    have hle : q.num.natAbs ≤ k.divisors.card := Nat.le_of_dvd htau_pos hdvd_tau
    change ((k.divisors.card : ℤ) ≥ q.num)
    rw [hnum_eq]
    exact_mod_cast hle
  · intro k hk hodd
    rcases hk with ⟨hkpos, ⟨m, hm⟩⟩
    refine ⟨hodd, ?_⟩
    have hq : (ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ) = (m : ℚ) := by
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      rw [hm]
      push_cast
      field_simp [hk_ne]
    have hnum : ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num = (m : ℤ) := by
      rw [hq]
      simp
    have hsum_le : ArithmeticFunction.sigma 1 k ≤ k.divisors.card * k := by
      rw [ArithmeticFunction.sigma_apply]
      calc
        ∑ d ∈ k.divisors, d ^ 1 = ∑ d ∈ k.divisors, d := by simp
        _ ≤ ∑ _d ∈ k.divisors, k := Finset.sum_le_sum fun d hd => Nat.le_of_dvd hkpos (Nat.dvd_of_mem_divisors hd)
        _ = k.divisors.card * k := by simp
    have hm_le : m ≤ k.divisors.card := by
      rw [hm] at hsum_le
      nlinarith
    change ((k.divisors.card : ℤ) ≥ ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num)
    rw [hnum]
    exact_mod_cast hm_le
