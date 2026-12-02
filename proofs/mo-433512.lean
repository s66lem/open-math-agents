import OMAStatements.S_mo_433512

open OMA.S_mo_433512 Filter
open scoped Topology

private lemma normalizedDivisorLimit (i q : ℕ) (hi : 2 ≤ i) (hq : q ∈ i.primeFactors) :
    Tendsto (fun s : ℝ => (1 / (i : ℝ) ^ s) * (1 - (q : ℝ) ^ (s / 2)) ^ 2)
      atTop (𝓝 (if q = i then (1 : ℝ) else 0)) := by
  have hi₁ : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have hi₀ : (0 : ℝ) < i := zero_lt_one.trans hi₁
  have hqp := Nat.mem_primeFactors.mp hq
  have hqle : q ≤ i := Nat.le_of_dvd (by omega) hqp.2.1
  have hhalf : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
  have ha : Tendsto (fun s : ℝ => (1 / (i : ℝ)) ^ (s / 2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_atTop_of_base_lt_one _ ?_ ?_).comp hhalf
    · have hh : 0 ≤ 1 / (i : ℝ) := by positivity
      linarith
    · exact (div_lt_iff₀ hi₀).mpr (by linarith)
  have hb : Tendsto (fun s : ℝ => ((q : ℝ) / i) ^ (s / 2)) atTop
      (𝓝 (if q = i then (1 : ℝ) else 0)) := by
    by_cases he : q = i
    · subst q
      simpa [div_self hi₀.ne'] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
    · have hlt : (q : ℝ) < i := by exact_mod_cast lt_of_le_of_ne hqle he
      simp only [he, if_false]
      refine (tendsto_rpow_atTop_of_base_lt_one _ ?_ ((div_lt_iff₀ hi₀).mpr ?_)).comp hhalf
      · have hh : 0 ≤ (q : ℝ) / i := by positivity
        linarith
      · simpa using hlt
  have heq (s : ℝ) : (1 / (i : ℝ) ^ s) * (1 - (q : ℝ) ^ (s / 2)) ^ 2 =
      ((1 / (i : ℝ)) ^ (s / 2) - ((q : ℝ) / i) ^ (s / 2)) ^ 2 := by
    rw [Real.div_rpow zero_le_one hi₀.le, Real.div_rpow (Nat.cast_nonneg q) hi₀.le,
      Real.one_rpow, ← sub_div, div_pow]
    have hd : ((i : ℝ) ^ (s / 2)) ^ 2 = (i : ℝ) ^ s := by
      rw [pow_two, ← Real.rpow_add hi₀, show s / 2 + s / 2 = s by ring]
    rw [hd]
    ring
  rw [show (fun s : ℝ => (1 / (i : ℝ) ^ s) * (1 - (q : ℝ) ^ (s / 2)) ^ 2) =
      (fun s => ((1 / (i : ℝ)) ^ (s / 2) - ((q : ℝ) / i) ^ (s / 2)) ^ 2) from funext heq]
  by_cases h : q = i <;> simpa [h, neg_one_sq] using (ha.sub hb).pow 2

private lemma primeSummandLimit (n i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + e s i))
      atTop (𝓝 (if i.Prime then (1 : ℝ) else 0)) := by
  have hi₁ : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have hi₀ : (0 : ℝ) < i := zero_lt_one.trans hi₁
  have ha : Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (Nat.primeCounting (n / i) : ℝ))
      atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => (1 / (i : ℝ)) ^ s) atTop (𝓝 0) := by
      refine tendsto_rpow_atTop_of_base_lt_one _ ?_ ((div_lt_iff₀ hi₀).mpr ?_)
      · have hh : 0 ≤ 1 / (i : ℝ) := by positivity
        linarith
      · simpa using hi₁
    simpa only [Real.div_rpow zero_le_one hi₀.le, Real.one_rpow, zero_mul] using
      h.mul_const (Nat.primeCounting (n / i) : ℝ)
  have hb := tendsto_finsetSum i.primeFactors
    (fun q hq => normalizedDivisorLimit i q hi hq)
  have hs : (∑ q ∈ i.primeFactors, if q = i then (1 : ℝ) else 0) =
      (if i.Prime then 1 else 0) := by
    have hmem : i ∈ i.primeFactors ↔ i.Prime :=
      ⟨fun h => (Nat.mem_primeFactors.mp h).1, Nat.Prime.mem_primeFactors_self⟩
    simp [Finset.sum_ite_eq', hmem]
  rw [hs] at hb
  simpa only [e, mul_add, Finset.mul_sum, zero_add] using ha.add hb

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n _
  have hz : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (𝓝 1) := by
    have h := LSeries.tendsto_atTop (f := (1 : ℕ → ℂ)) (by
      rw [LSeries.abscissaOfAbsConv_one]
      exact EReal.coe_lt_top 1)
    have hc : Tendsto (fun s : ℝ => riemannZeta (s : ℂ)) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      exact LSeries_one_eq_riemannZeta (by simpa using hs)
    have hr : Tendsto Complex.re (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ).re)) :=
      Complex.continuous_re.tendsto 1
    have hcomp : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (𝓝 ((1 : ℂ).re)) :=
      hr.comp hc
    simpa only [Complex.one_re] using hcomp
  have hz' : Tendsto (fun s : ℝ => 2 * (riemannZeta (s : ℂ)).re - 1) atTop (𝓝 1) := by
    convert (hz.const_mul (2 : ℝ)).sub_const 1 using 1 <;> norm_num
  have hsum := tendsto_finsetSum (Finset.Icc 2 n)
    (fun i hi => primeSummandLimit n i (Finset.mem_Icc.mp hi).1)
  have hset : (Finset.Icc 2 n).filter Nat.Prime = n.primesLE := by
    ext p
    simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpn, hp⟩
      exact ⟨⟨hp.two_le, by omega⟩, hp⟩
  have hcount : (∑ i ∈ Finset.Icc 2 n, if i.Prime then (1 : ℝ) else 0) =
      (Nat.primeCounting n : ℝ) := by
    rw [← Finset.sum_filter, hset]
    simp [Nat.primesLE_card_eq_primeCounting]
  rw [hcount] at hsum
  have h₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [Pi.div_apply, div_one, one_mul] using (h₁.div hz' one_ne_zero).mul hsum
