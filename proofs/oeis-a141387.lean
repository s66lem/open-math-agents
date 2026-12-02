import OMAStatements.S_oeis_a141387

open OMA.S_oeis_a141387

private lemma sum_raising_sq (n : ℕ) (k : Fin (n + 1)) :
    (∑ j : Fin (n + 1), raising n k j * raising n k j) +
      (∑ j : Fin (n + 1), raising n j k * raising n j k) =
      (triangle n k.val : ℂ) := by
  have h1 : ∑ j : Fin (n + 1), raising n k j * raising n k j =
      if 0 < k.val then (((n - (k.val - 1)) * k.val : ℕ) : ℂ) else 0 := by
    by_cases hk : 0 < k.val
    · rw [if_pos hk]
      let j₀ : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [raising, j₀]
        have heq : k.val = k.val - 1 + 1 := by omega
        rw [if_pos heq]
        simp only [show k.val - 1 + 1 = k.val from heq.symm]
        norm_cast
        exact Real.mul_self_sqrt (Nat.cast_nonneg _)
      · intro j _ hne
        have hneq : k.val ≠ j.val + 1 := by
          intro h
          apply hne
          ext
          simp only [j₀]
          omega
        simp [raising, hneq]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro j _
      have hneq : k.val ≠ j.val + 1 := by omega
      simp [raising, hneq]
  have h2 : ∑ j : Fin (n + 1), raising n j k * raising n j k =
      if k.val < n then (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0 := by
    by_cases hk : k.val < n
    · rw [if_pos hk]
      let j₁ : Fin (n + 1) := ⟨k.val + 1, by omega⟩
      rw [Finset.sum_eq_single j₁]
      · simp only [raising, j₁, ↓reduceIte]
        norm_cast
        exact Real.mul_self_sqrt (Nat.cast_nonneg _)
      · intro j _ hne
        have hneq : j.val ≠ k.val + 1 := by
          intro h
          apply hne
          ext
          exact h
        simp [raising, hneq]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro j _
      have hneq : j.val ≠ k.val + 1 := by omega
      simp [raising, hneq]
  rw [h1, h2]
  have hkn : k.val ≤ n := by omega
  have hnat : (if 0 < k.val then (n - (k.val - 1)) * k.val else 0) +
      (if k.val < n then (n - k.val) * (k.val + 1) else 0) = triangle n k.val := by
    unfold triangle
    by_cases hk : 0 < k.val
    · have hpred : n - (k.val - 1) = n - k.val + 1 := by omega
      rw [if_pos hk, hpred]
      by_cases hlt : k.val < n
      · rw [if_pos hlt]
        have hn : n = (n - k.val) + k.val := by omega
        conv_rhs => enter [1]; rw [hn]
        ring
      · have hkn' : k.val = n := by omega
        simp [hlt, hkn']
    · have hk0 : k.val = 0 := by omega
      cases n <;> simp [hk0]
  have hcast := congrArg (fun m : ℕ => (m : ℂ)) hnat
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  have hcross : ∀ j : Fin (n + 1), raising n k j * raising n j k = 0 := by
    intro j
    by_cases h1 : k.val = j.val + 1
    · have h2 : j.val ≠ k.val + 1 := by omega
      simp [raising, h2]
    · simp [raising, h1]
  have hsq := sum_raising_sq n k
  constructor
  · simp only [J₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    have hsum :
        ∑ j : Fin (n + 1),
          ((1 / 2 : ℂ) * (raising n k j + raising n j k)) *
          ((1 / 2 : ℂ) * (raising n j k + raising n k j)) =
        (1 / 4 : ℂ) * ((∑ j : Fin (n + 1), raising n k j * raising n k j) +
          (∑ j : Fin (n + 1), raising n j k * raising n j k)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc := hcross j
      linear_combination (1 / 2 : ℂ) * hc
    rw [hsum, hsq]
    ring
  · simp only [J₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    have hsum :
        ∑ j : Fin (n + 1),
          ((-Complex.I / 2 : ℂ) * (raising n k j - raising n j k)) *
          ((-Complex.I / 2 : ℂ) * (raising n j k - raising n k j)) =
        (1 / 4 : ℂ) * ((∑ j : Fin (n + 1), raising n k j * raising n k j) +
          (∑ j : Fin (n + 1), raising n j k * raising n j k)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc := hcross j
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(1 / 2 : ℂ) * hc +
        (-(1 / 4 : ℂ) * (raising n k j * raising n k j + raising n j k * raising n j k) +
          (1 / 2 : ℂ) * (raising n k j * raising n j k)) * hI
    rw [hsum, hsq]
    ring
