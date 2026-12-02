import OMAStatements.S_mo_294627

theorem OMA.solution : type_of% @OMA.S_mo_294627.main := by
  intro x hx
  have hr_lt : Real.exp (-(x / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nonneg : 0 ≤ Real.exp (-(x / 2)) := (Real.exp_pos _).le
  have hnat : Summable (fun n : ℕ => Real.exp (-(x / 2) * (n : ℝ))) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(x / 2))) ^ n) :=
      summable_geometric_of_lt_one hr_nonneg hr_lt
    convert hgeom using 1
    ext n
    rw [← Real.exp_nat_mul]
    ring_nf
  have hint : Summable (fun n : ℤ => Real.exp (-(x / 2) * |(n : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine hnat.congr fun n => ?_
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    · refine hnat.congr fun n => ?_
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hprod : Summable (fun q : ℤ × ℤ =>
      Real.exp (-(x / 2) * |(q.1 : ℝ)|) * Real.exp (-(x / 2) * |(q.2 : ℝ)|)) :=
    hint.mul_of_nonneg hint (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun q => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : ((|(q.1 : ℝ)| + |(q.2 : ℝ)|) / 2) ^ 2 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
    have h1 : |(q.1 : ℝ)| ^ 2 = (q.1 : ℝ) ^ 2 := sq_abs _
    have h2 : |(q.2 : ℝ)| ^ 2 = (q.2 : ℝ) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|(q.1 : ℝ)| - |(q.2 : ℝ)|)]
  have hsqrt : (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / 2 ≤ Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hle
  nlinarith
