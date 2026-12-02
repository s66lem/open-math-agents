import OMAStatements.S_mo_302997

open scoped Matrix.Norms.Frobenius
open Matrix

private lemma stochasticNorm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin d)) : ‖A‖ ≤ Real.sqrt d := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  calc
    (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)) ≤ ∑ i : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Matrix.sum_row_of_mem_rowStochastic hA i]
      apply Finset.sum_le_sum
      intro j _
      have h0 : 0 ≤ A i j := Matrix.nonneg_of_mem_rowStochastic hA
      have h1 : A i j ≤ 1 := Matrix.le_one_of_mem_rowStochastic hA
      rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg h0]
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
    _ = (d : ℝ) := by simp

private lemma matrixPowerDifference {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    A ^ n - B ^ n = ∑ i ∈ Finset.range n, A ^ i * (A - B) * B ^ (n - (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs :
          (∑ i ∈ Finset.range n, A ^ i * (A - B) * B ^ (n + 1 - (i + 1))) =
            (A ^ n - B ^ n) * B := by
        rw [ih, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hl := Finset.mem_range.mp hi
        rw [show n + 1 - (i + 1) = n - (i + 1) + 1 by omega, pow_succ, ← mul_assoc]
      rw [hs, Nat.sub_self, pow_zero, mul_one]
      simp only [pow_succ]
      noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_302997.main := by
  intro d n P Δ hP hQ
  let Q := P + Δ
  have hQ' : Q ∈ Matrix.rowStochastic ℝ (Fin d) := hQ
  change ‖Q ^ n - P ^ n‖ ≤ _
  refine le_min ?_ ?_
  · rw [matrixPowerDifference]
    have hdiff : Q - P = Δ := by dsimp [Q]; abel
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i ∈ Finset.range n, ‖Q ^ i * Δ * P ^ (n - (i + 1))‖)
          ≤ ∑ _i ∈ Finset.range n, (d : ℝ) * ‖Δ‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hi := stochasticNorm (pow_mem hQ' i)
        have hp := stochasticNorm (pow_mem hP (n - (i + 1)))
        calc
          ‖Q ^ i * Δ * P ^ (n - (i + 1))‖ ≤ (‖Q ^ i‖ * ‖Δ‖) * ‖P ^ (n - (i + 1))‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
          _ ≤ (Real.sqrt d * ‖Δ‖) * Real.sqrt d :=
            mul_le_mul (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) hp
              (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          _ = (d : ℝ) * ‖Δ‖ := by
            rw [mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      _ = (n : ℝ) * d * ‖Δ‖ := by simp [mul_assoc]
  · have ha := stochasticNorm (pow_mem hQ' n)
    have hb := stochasticNorm (pow_mem hP n)
    have ht := norm_sub_le (Q ^ n) (P ^ n)
    linarith
