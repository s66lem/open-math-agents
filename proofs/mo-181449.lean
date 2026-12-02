import OMAStatements.S_mo_181449

private lemma natDegree_shift_sub_le {d : ℕ} {f : Polynomial ℂ} (hf : f.natDegree ≤ d + 1) :
    (f.comp (Polynomial.X + 1) - f).natDegree ≤ d := by
  have hdeg1 : (Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 := by
    simpa only [Polynomial.C_1] using (Polynomial.natDegree_X_add_C (1 : ℂ))
  by_cases hlt : f.natDegree ≤ d
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hlt)
    rw [Polynomial.natDegree_comp]
    rw [hdeg1, mul_one]
    exact hlt
  · have heq : f.natDegree = d + 1 := by omega
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hle : (f.comp (Polynomial.X + 1)).natDegree ≤ d + 1 := by
      rw [Polynomial.natDegree_comp, hdeg1, mul_one]; exact hf
    by_cases hk2 : d + 1 < k
    · rw [Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hk2),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hk2), sub_self]
    · have hkd : k = d + 1 := by omega
      subst hkd
      rw [Polynomial.coeff_sub, ← heq, ← Polynomial.leadingCoeff]
      have hlc : (f.comp (Polynomial.X + 1)).coeff f.natDegree = f.leadingCoeff := by
        have hmon : (Polynomial.X + 1 : Polynomial ℂ).Monic := by
          simpa only [Polynomial.C_1] using (Polynomial.monic_X_add_C (1 : ℂ))
        have hdeg : (f.comp (Polynomial.X + 1)).natDegree = f.natDegree := by
          rw [Polynomial.natDegree_comp, hdeg1, mul_one]
        rw [← hdeg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_comp (by
          rw [hdeg1]; decide), hmon.leadingCoeff, one_pow, mul_one]
      rw [hlc, sub_self]

private lemma fwd_diff_zero : ∀ (d : ℕ) (f : Polynomial ℂ), f.natDegree ≤ d → ∀ a : ℂ,
    ∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * f.eval (a + j) = 0 := by
  intro d
  induction d with
  | zero =>
    intro f hf a
    have hconst : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    rw [hconst]
    simp [Finset.sum_range_succ]
  | succ d ih =>
    intro f hf a
    let g : Polynomial ℂ := f.comp (Polynomial.X + 1) - f
    have hg : g.natDegree ≤ d := natDegree_shift_sub_le hf
    have hgeval : ∀ x : ℂ, g.eval x = f.eval (x + 1) - f.eval x := by
      intro x
      simp [g, Polynomial.eval_sub, Polynomial.eval_comp]
    have h0 := ih g hg a
    have hsplit :
        ∑ j ∈ Finset.range (d + 3), (-1 : ℂ) ^ j * ((d + 2).choose j : ℂ) * f.eval (a + j) =
        -(∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * g.eval (a + j)) := by
      have hsum_g :
          ∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * g.eval (a + j) =
          (∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * f.eval (a + (j + 1 : ℕ))) -
          (∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * f.eval (a + j)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hgeval]
        push_cast
        ring
      rw [hsum_g, neg_sub]
      rw [Finset.sum_range_succ' _ (d + 2)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
      rw [Finset.sum_range_succ' (fun j => (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * f.eval (a + j)) (d + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
      rw [Finset.sum_range_succ (fun j => (-1 : ℂ) ^ (j + 1) * ((d + 2).choose (j + 1) : ℂ) * f.eval (a + (j + 1 : ℕ))) (d + 1)]
      rw [Finset.sum_range_succ (fun j => (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * f.eval (a + (j + 1 : ℕ))) (d + 1)]
      simp only [Nat.choose_self, Nat.cast_one, mul_one]
      have hmid :
          ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ (j + 1) * ((d + 2).choose (j + 1) : ℂ) * f.eval (a + (j + 1 : ℕ)) =
          (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℂ) * f.eval (a + (j + 1 : ℕ))) -
          (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * ((d + 1).choose j : ℂ) * f.eval (a + (j + 1 : ℕ))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      rw [hmid]
      ring
    rw [hsplit, h0, neg_zero]

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := by
  intro d f hf
  have h1 : f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
      ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
    have h0 := fwd_diff_zero d f hf (-1)
    rw [Finset.sum_range_succ'] at h0
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at h0
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (-1 : ℂ) ^ (k + 1) * ((d + 1).choose (k + 1) : ℂ) * f.eval (-1 + ((k + 1 : ℕ) : ℂ)) =
        -(((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)) := by
      intro k _
      have hk : (-1 : ℂ) + ((k + 1 : ℕ) : ℂ) = (k : ℂ) := by push_cast; ring
      rw [hk]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib] at h0
    exact eq_of_sub_eq_zero (by linear_combination h0)
  refine ⟨h1, ?_⟩
  intro M hM
  rw [h1]
  calc
    ‖∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (d + 1), ‖((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) * M := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hM k (by omega)) (Nat.cast_nonneg _)
    _ = (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ)) * M := by
        rw [Finset.sum_mul]
    _ = (2 ^ (d + 1) - 1) * M := by
        congr 1
        have hch := Nat.sum_range_choose (d + 1)
        rw [Finset.sum_range_succ'] at hch
        simp only [Nat.choose_zero_right] at hch
        have hnat : ∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1) = 2 ^ (d + 1) - 1 := by omega
        have hge1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        have hcast : ((∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1) : ℕ) : ℝ) =
            ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sum] at hcast
        rw [hcast, Nat.cast_sub hge1]
        norm_num
