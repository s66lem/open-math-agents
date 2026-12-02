import OMAStatements.S_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  have hchoose : ∀ k : ℕ,
      (Nat.choose (3 * k) k : ℚ) * (k.factorial : ℚ) * ((2 * k).factorial : ℚ) =
        ((3 * k).factorial : ℚ) := by
    intro k
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have hsub : 3 * k - k = 2 * k := by omega
    rw [hsub] at h
    exact_mod_cast h
  intro n
  induction n with
  | zero =>
    simp [OMA.S_mse_2084716.aTerm, OMA.S_mse_2084716.bTerm]
  | succ n ih =>
    rcases ih with ⟨iha, ihb⟩
    have hf1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((3 * n + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    constructor
    · simp only [OMA.S_mse_2084716.aTerm]
      rw [iha]
      have h2 : ((2 * (n + 1)).factorial : ℚ) =
          (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ) := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have h3 : ((3 * (n + 1) + 2).factorial : ℚ) =
          (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) * (3 * (n : ℚ) + 3) * ((3 * n + 2).factorial : ℚ) := by
        rw [show 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have h1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [h1, h2, h3]
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hn4 : (n : ℚ) + 4 / 3 ≠ 0 := by positivity
      have hn5 : (n : ℚ) + 5 / 3 ≠ 0 := by positivity
      have h35 : 3 * (n : ℚ) + 5 ≠ 0 := by positivity
      have h34 : 3 * (n : ℚ) + 4 ≠ 0 := by positivity
      have h33 : 3 * (n : ℚ) + 3 ≠ 0 := by positivity
      field_simp
      ring
    · simp only [OMA.S_mse_2084716.bTerm]
      rw [ihb]
      have hc1 := hchoose (n + 1)
      have hc2 := hchoose (n + 2)
      have hch1 : (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      have hch2 : (Nat.choose (3 * (n + 2)) (n + 2) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      have hratio : (Nat.choose (3 * (n + 2)) (n + 2) : ℚ) *
          (((n : ℚ) + 2) * (2 * (n : ℚ) + 4) * (2 * (n : ℚ) + 3)) =
          (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) *
          ((3 * (n : ℚ) + 6) * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4)) := by
        have hfac1 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac2 : ((2 * (n + 2)).factorial : ℚ) =
            (2 * (n : ℚ) + 4) * (2 * (n : ℚ) + 3) * ((2 * (n + 1)).factorial : ℚ) := by
          rw [show 2 * (n + 2) = 2 * (n + 1) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hfac3 : ((3 * (n + 2)).factorial : ℚ) =
            (3 * (n : ℚ) + 6) * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) * ((3 * (n + 1)).factorial : ℚ) := by
          rw [show 3 * (n + 2) = 3 * (n + 1) + 1 + 1 + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hnz : ((n + 1).factorial : ℚ) * ((2 * (n + 1)).factorial : ℚ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        apply mul_right_cancel₀ hnz
        calc (Nat.choose (3 * (n + 2)) (n + 2) : ℚ) *
              (((n : ℚ) + 2) * (2 * (n : ℚ) + 4) * (2 * (n : ℚ) + 3)) *
              (((n + 1).factorial : ℚ) * ((2 * (n + 1)).factorial : ℚ))
            = (Nat.choose (3 * (n + 2)) (n + 2) : ℚ) * ((n + 2).factorial : ℚ) *
                ((2 * (n + 2)).factorial : ℚ) := by rw [hfac1, hfac2]; ring
          _ = ((3 * (n + 2)).factorial : ℚ) := hc2
          _ = (3 * (n : ℚ) + 6) * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) *
                ((3 * (n + 1)).factorial : ℚ) := hfac3
          _ = (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) *
                ((3 * (n : ℚ) + 6) * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4)) *
                (((n + 1).factorial : ℚ) * ((2 * (n + 1)).factorial : ℚ)) := by rw [← hc1]; ring
      have hratio' : (Nat.choose (3 * (n + 2)) (n + 2) : ℚ) *
            (2 * ((n : ℚ) + 2) * (2 * (n : ℚ) + 3)) =
          (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) *
            (3 * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4)) := by
        apply mul_right_cancel₀ (show (n : ℚ) + 2 ≠ 0 by positivity)
        linear_combination hratio
      have hden1 : ((n : ℚ) + 1) * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) *
          (((n : ℚ) + 4 / 3) * ((n : ℚ) + 5 / 3)) * 27 ≠ 0 := by positivity
      have hden2 : ((n : ℚ) + 2) * (Nat.choose (3 * (n + 2)) (n + 2) : ℚ) ≠ 0 := by positivity
      have hlhs : 3 / (((n + 1 : ℕ) : ℚ) * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ)) *
            (((n : ℚ) + 1) * ((n : ℚ) + 3 / 2) / (((n : ℚ) + 4 / 3) * ((n : ℚ) + 5 / 3))) * (4 / 27) =
          (3 * ((n : ℚ) + 1) * ((n : ℚ) + 3 / 2) * 4) /
            (((n : ℚ) + 1) * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) *
              (((n : ℚ) + 4 / 3) * ((n : ℚ) + 5 / 3)) * 27) := by
        push_cast
        field_simp [hch1, hn1, hn4, hn5] <;> ring
      have hrhs : 3 / (((n + 1 + 1 : ℕ) : ℚ) * (Nat.choose (3 * (n + 1 + 1)) (n + 1 + 1) : ℚ)) =
          3 / (((n : ℚ) + 2) * (Nat.choose (3 * (n + 2)) (n + 2) : ℚ)) := by
        push_cast; ring
      rw [hlhs, hrhs, div_eq_div_iff hden1 hden2]
      linear_combination 3 * ((n : ℚ) + 1) * hratio'
