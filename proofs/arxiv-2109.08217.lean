import OMAStatements.S_arxiv_2109_08217

open OMA.S_arxiv_2109_08217 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hne hrec
  have hK : ∀ a b : F, a ≠ 0 → b ≠ 0 → K a b = (a ^ 2 + b ^ 2 + 1) / (a * b) := by
    intro a b ha hb
    simp only [K]
    field_simp
  have hstep : ∀ n : ℤ, K (x (n + 1)) (x (n + 2)) = K (x n) (x (n + 1)) := by
    intro n
    rw [hK _ _ (hne (n + 1)) (hne (n + 2)), hK _ _ (hne n) (hne (n + 1)),
      div_eq_div_iff (mul_ne_zero (hne (n + 1)) (hne (n + 2))) (mul_ne_zero (hne n) (hne (n + 1)))]
    linear_combination x (n + 1) * (x (n + 2) - x n) * hrec n
  have h0 : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 0) (x 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have h1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [h1]
      exact (hstep (k : ℤ)).trans ih
    | pred k ih =>
      have hs := hstep (-(k : ℤ) - 1)
      have h1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      have h2 : -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 := by ring
      rw [h1, h2] at hs
      rw [h1]
      exact hs.symm.trans ih
  have hconst : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 1) (x 2) := fun n => (h0 n).trans (h0 1).symm
  refine ⟨hconst, fun n => ?_⟩
  rw [← hconst n, hK _ _ (hne n) (hne (n + 1))]
  apply mul_left_cancel₀ (mul_ne_zero (hne n) (hne (n + 1)))
  have hmul : (x n * x (n + 1)) * ((x n ^ 2 + x (n + 1) ^ 2 + 1) / (x n * x (n + 1))) =
      x n ^ 2 + x (n + 1) ^ 2 + 1 :=
    mul_div_cancel₀ _ (mul_ne_zero (hne n) (hne (n + 1)))
  have hr := hrec n
  calc (x n * x (n + 1)) * (x (n + 2) - (x n ^ 2 + x (n + 1) ^ 2 + 1) / (x n * x (n + 1)) * x (n + 1) + x n)
      = (x n * x (n + 1)) * x (n + 2) -
          ((x n * x (n + 1)) * ((x n ^ 2 + x (n + 1) ^ 2 + 1) / (x n * x (n + 1)))) * x (n + 1) +
          (x n * x (n + 1)) * x n := by ring
    _ = (x n * x (n + 1)) * x (n + 2) - (x n ^ 2 + x (n + 1) ^ 2 + 1) * x (n + 1) +
          (x n * x (n + 1)) * x n := by rw [hmul]
    _ = (x n * x (n + 1)) * 0 := by linear_combination x (n + 1) * hr
