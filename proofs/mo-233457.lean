import OMAStatements.S_mo_233457
import Mathlib

private def qDen (q n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, (q ^ n - q ^ k)

private lemma qDen_succ (q n : ℕ) (hq : 2 ≤ q) :
    qDen q (n + 1) = (q ^ (n + 1) - 1) * q ^ n * qDen q n := by
  unfold qDen
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  have hterm : ∀ k ∈ Finset.range n, q ^ (n + 1) - q ^ (k + 1) = q * (q ^ n - q ^ k) := by
    intro k _
    rw [pow_succ', pow_succ', Nat.mul_sub]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

private lemma qDen_pos (q n : ℕ) (hq : 2 ≤ q) : 0 < qDen q n := by
  induction n with
  | zero => simp [qDen]
  | succ n ih =>
    rw [qDen_succ q n hq]
    have h1 : 1 < q ^ (n + 1) := one_lt_pow₀ (by omega) (Nat.succ_ne_zero n)
    have h2 : 0 < q ^ n := pow_pos (by omega) n
    exact Nat.mul_pos (Nat.mul_pos (by omega) h2) ih

private lemma qDen_dvd_of_le (q : ℕ) (hq : 2 ≤ q) : ∀ {m n : ℕ}, m ≤ n → qDen q m ∣ qDen q n := by
  intro m n hmn
  induction hmn with
  | refl => exact dvd_rfl
  | step _ ih =>
    rw [qDen_succ q _ hq]
    exact dvd_mul_of_dvd_right ih _

private lemma qDen_cast (q n : ℕ) (hq : 2 ≤ q) :
    (qDen q n : ℝ) = ∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k) := by
  unfold qDen
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  have hle : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt hkn)
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

private lemma qDen_shift_ge (q n k : ℕ) (hq : 2 ≤ q) :
    qDen q n * (q ^ (n + 1) - 1) ^ k ≤ qDen q (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, qDen_succ q (n + k) hq, pow_succ]
    have h1 : q ^ (n + 1) - 1 ≤ q ^ (n + k + 1) - 1 := by
      have : q ^ (n + 1) ≤ q ^ (n + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : 1 ≤ q ^ (n + k) := Nat.one_le_pow _ _ (by omega)
    calc
      qDen q n * ((q ^ (n + 1) - 1) ^ k * (q ^ (n + 1) - 1))
          = (q ^ (n + 1) - 1) * (qDen q n * (q ^ (n + 1) - 1) ^ k) := by ring
      _ ≤ (q ^ (n + k + 1) - 1) * qDen q (n + k) := Nat.mul_le_mul h1 ih
      _ ≤ (q ^ (n + k + 1) - 1) * q ^ (n + k) * qDen q (n + k) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2)

theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  let f : ℕ → ℝ := fun n => 1 / (qDen q n : ℝ)
  have hf_eq : (fun n : ℕ => 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) = f := by
    ext n; simp [f, qDen_cast q n hq]
  rw [hf_eq]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hsum : Summable f := by
    have hgeom3 : Summable (fun n : ℕ => ((1 / 3 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hshift : Summable (fun n : ℕ => f (n + 1)) := by
      refine Summable.of_nonneg_of_le (fun n => by
        simp only [f]
        have := qDen_pos q (n + 1) hq
        positivity) (fun n => ?_) hgeom3
      simp only [f]
      have hge := qDen_shift_ge q 1 n hq
      have hq2 : 3 ≤ q ^ 2 - 1 := by
        have : 4 ≤ q ^ 2 := by nlinarith
        omega
      have hden1 : 1 ≤ qDen q 1 := qDen_pos q 1 hq
      have h3 : 3 ^ n ≤ qDen q (1 + n) := by
        calc
          3 ^ n = 1 * 3 ^ n := (one_mul _).symm
          _ ≤ qDen q 1 * (q ^ (1 + 1) - 1) ^ n := Nat.mul_le_mul hden1 (Nat.pow_le_pow_left hq2 n)
          _ ≤ qDen q (1 + n) := hge
      rw [Nat.add_comm 1 n] at h3
      have h3r : (3 : ℝ) ^ n ≤ (qDen q (n + 1) : ℝ) := by exact_mod_cast h3
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h3r
    exact (summable_nat_add_iff 1).mp hshift
  rw [irrational_iff_ne_rational]
  rintro a b hb_ne hab
  wlog hb_pos : 0 < b generalizing a b
  · push Not at hb_pos
    have hneg : 0 < -b := by omega
    exact this (-a) (-b) (by omega) (by rw [hab]; push_cast; ring) hneg
  set bN : ℕ := b.toNat
  have hbN_eq : (bN : ℤ) = b := Int.toNat_of_nonneg (le_of_lt hb_pos)
  have hbN_pos : 0 < bN := by omega
  set n : ℕ := bN + 2
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  have htail_pos : 0 < ∑' k : ℕ, f (k + (n + 1)) := by
    have hts : Summable (fun k : ℕ => f (k + (n + 1))) := (summable_nat_add_iff (n + 1)).mpr hsum
    have h0 : 0 < f (0 + (n + 1)) := by
      simp only [f]
      have := qDen_pos q (0 + (n + 1)) hq
      positivity
    exact h0.trans_le (hts.le_tsum 0 fun k _ => by
      simp only [f]
      have := qDen_pos q (k + (n + 1)) hq
      positivity)
  have htail_le : (qDen q n : ℝ) * ∑' k : ℕ, f (k + (n + 1)) ≤ 1 / ((q ^ (n + 1) - 2 : ℕ) : ℝ) := by
    have hqn_pos : (0 : ℝ) < (qDen q n : ℝ) := by exact_mod_cast qDen_pos q n hq
    set r : ℕ := q ^ (n + 1) - 1
    have hr_ge : 3 ≤ r := by
      have : 4 ≤ q ^ (n + 1) := by
        have h1 : 2 ^ 2 ≤ q ^ (n + 1) :=
          (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
        simpa using h1
      omega
    have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    have hterm : ∀ k : ℕ, (qDen q n : ℝ) * f (k + (n + 1)) ≤ (r : ℝ)⁻¹ * ((r : ℝ)⁻¹) ^ k := by
      intro k
      simp only [f]
      have hge := qDen_shift_ge q n (k + 1) hq
      have hcomm : n + (k + 1) = k + (n + 1) := by omega
      rw [hcomm] at hge
      have hger : (qDen q n : ℝ) * (r : ℝ) ^ (k + 1) ≤ (qDen q (k + (n + 1)) : ℝ) := by
        exact_mod_cast hge
      have hden_pos : (0 : ℝ) < (qDen q (k + (n + 1)) : ℝ) := by
        exact_mod_cast qDen_pos q (k + (n + 1)) hq
      rw [mul_one_div, div_le_iff₀ hden_pos]
      calc
        (qDen q n : ℝ) = (r : ℝ)⁻¹ * ((r : ℝ)⁻¹) ^ k * ((qDen q n : ℝ) * (r : ℝ) ^ (k + 1)) := by
          rw [inv_pow, pow_succ']
          field_simp [ne_of_gt (lt_trans zero_lt_one hr_gt1)] <;> ring
        _ ≤ (r : ℝ)⁻¹ * ((r : ℝ)⁻¹) ^ k * (qDen q (k + (n + 1)) : ℝ) :=
          mul_le_mul_of_nonneg_left hger (by positivity)
    have hgeom : Summable (fun k : ℕ => (r : ℝ)⁻¹ * ((r : ℝ)⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr_gt1)).mul_left _
    have hts : Summable (fun k : ℕ => (qDen q n : ℝ) * f (k + (n + 1))) :=
      ((summable_nat_add_iff (n + 1)).mpr hsum).mul_left _
    rw [← tsum_mul_left]
    calc
      ∑' k : ℕ, (qDen q n : ℝ) * f (k + (n + 1))
          ≤ ∑' k : ℕ, (r : ℝ)⁻¹ * ((r : ℝ)⁻¹) ^ k := hts.tsum_le_tsum hterm hgeom
      _ = (r : ℝ)⁻¹ * ∑' k : ℕ, ((r : ℝ)⁻¹) ^ k := tsum_mul_left
      _ = (r : ℝ)⁻¹ * (1 - (r : ℝ)⁻¹)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr_gt1)]
      _ = 1 / ((q ^ (n + 1) - 2 : ℕ) : ℝ) := by
        have hr_cast : ((q ^ (n + 1) - 2 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          have hn : q ^ (n + 1) - 2 + 1 = r := by omega
          have hc : ((q ^ (n + 1) - 2 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hn
          linarith
        rw [hr_cast]
        field_simp [ne_of_gt (lt_trans zero_lt_one hr_gt1), sub_ne_zero.mpr (ne_of_gt hr_gt1)]
  -- Now multiply the split equation by bN * qDen q n
  let intPart : ℕ := bN * ∑ m ∈ Finset.range (n + 1), qDen q n / qDen q m
  have hsum_int : (bN : ℝ) * (qDen q n : ℝ) * ∑ m ∈ Finset.range (n + 1), f m = (intPart : ℝ) := by
    simp only [intPart, Nat.cast_mul, Nat.cast_sum, f]
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hdvd : qDen q m ∣ qDen q n := qDen_dvd_of_le q hq hmn
    have hm_pos : (0 : ℝ) < (qDen q m : ℝ) := by exact_mod_cast qDen_pos q m hq
    rw [Nat.cast_div hdvd (ne_of_gt hm_pos), mul_one_div]
  have htot_int : (bN : ℝ) * (qDen q n : ℝ) * ∑' k : ℕ, f k = ((a * (qDen q n : ℤ)) : ℝ) := by
    rw [hab]
    have hb_eq : (b : ℝ) = (bN : ℝ) := by exact_mod_cast hbN_eq.symm
    rw [hb_eq]
    have hbN_ne : (bN : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hbN_pos
    push_cast
    field_simp [hbN_ne]
  have hdiff_eq : (bN : ℝ) * ((qDen q n : ℝ) * ∑' k : ℕ, f (k + (n + 1))) =
      ((a * (qDen q n : ℤ) - (intPart : ℤ)) : ℝ) := by
    have hmul := congrArg (fun x => (bN : ℝ) * (qDen q n : ℝ) * x) hsplit
    rw [mul_add, hsum_int, htot_int] at hmul
    push_cast at hmul ⊢
    linear_combination hmul
  have hdiff_pos : (0 : ℝ) < ((a * (qDen q n : ℤ) - (intPart : ℤ)) : ℝ) := by
    rw [← hdiff_eq]
    have hqn_pos : (0 : ℝ) < (qDen q n : ℝ) := by exact_mod_cast qDen_pos q n hq
    have hbN_rpos : (0 : ℝ) < (bN : ℝ) := by exact_mod_cast hbN_pos
    positivity
  have hdiff_lt1 : ((a * (qDen q n : ℤ) - (intPart : ℤ)) : ℝ) < 1 := by
    rw [← hdiff_eq]
    have hbN_rpos : (0 : ℝ) < (bN : ℝ) := by exact_mod_cast hbN_pos
    have h1 : (bN : ℝ) * ((qDen q n : ℝ) * ∑' k : ℕ, f (k + (n + 1))) ≤
        (bN : ℝ) * (1 / ((q ^ (n + 1) - 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left htail_le (le_of_lt hbN_rpos)
    have h2 : bN < q ^ (n + 1) - 2 := by
      have hpow : n + 2 ≤ 2 ^ (n + 1) := by
        have := Nat.lt_two_pow_self (n := n + 1)
        have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        have h4 := Nat.lt_two_pow_self (n := n)
        omega
      have hqpow : 2 ^ (n + 1) ≤ q ^ (n + 1) := Nat.pow_le_pow_left hq (n + 1)
      omega
    have h2r : (bN : ℝ) < ((q ^ (n + 1) - 2 : ℕ) : ℝ) := by exact_mod_cast h2
    have hden_pos : (0 : ℝ) < ((q ^ (n + 1) - 2 : ℕ) : ℝ) := by linarith
    calc
      (bN : ℝ) * ((qDen q n : ℝ) * ∑' k : ℕ, f (k + (n + 1)))
          ≤ (bN : ℝ) / ((q ^ (n + 1) - 2 : ℕ) : ℝ) := by rwa [mul_one_div] at h1
      _ < 1 := (div_lt_one hden_pos).mpr h2r
  have hint_pos : (0 : ℤ) < a * (qDen q n : ℤ) - (intPart : ℤ) := by exact_mod_cast hdiff_pos
  have hint_lt1 : a * (qDen q n : ℤ) - (intPart : ℤ) < 1 := by exact_mod_cast hdiff_lt1
  omega
