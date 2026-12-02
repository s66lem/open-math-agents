import OMAStatements.S_mo_458204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx
  let i0 : Fin n := ⟨0, hn⟩
  let M : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ x
  obtain ⟨im, -, hMm⟩ := Finset.exists_mem_eq_sup' ⟨i0, Finset.mem_univ i0⟩ x
  change M = x im at hMm
  have hleM : ∀ i : Fin n, x i ≤ M := fun i => Finset.le_sup' x (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (∑ i : Fin n, x i) / (n : ℝ) ≤ M := by
    rw [div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, x i ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => hleM i
      _ = M * (n : ℝ) := by simp [mul_comm]
  have h2 : M ≤ ∑ i : Fin n, x i := by
    rw [hMm]
    exact Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ im)
  have h3 : M ≤ ((∑ i : Fin n, x i) +
      √(((n : ℝ) - 1) * ((n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2))) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hnonneg : 0 ≤ (n : ℝ) * M - ∑ i : Fin n, x i := by
      have := (div_le_iff₀ hn_pos).mp h1
      linarith
    suffices hsq : ((n : ℝ) * M - ∑ i : Fin n, x i) ^ 2 ≤
        ((n : ℝ) - 1) * ((n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2) by
      have := Real.le_sqrt_of_sq_le hsq
      linarith
    let T : Finset (Fin n) := Finset.univ.erase im
    have hTcard : (T.card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ im), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn, Nat.cast_one]
    have hS1 : ∑ i ∈ T, x i = (∑ i : Fin n, x i) - M := by
      simpa only [T, hMm] using
        (Finset.sum_erase_eq_sub (f := x) (Finset.mem_univ im))
    have hS2 : ∑ i ∈ T, x i ^ 2 = (∑ i : Fin n, x i ^ 2) - M ^ 2 := by
      simpa only [T, hMm] using
        (Finset.sum_erase_eq_sub (f := fun i => x i ^ 2) (Finset.mem_univ im))
    have hcs : (∑ i ∈ T, x i) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, x i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := T) (f := x)
    rw [hTcard, hS1, hS2] at hcs
    nlinarith
  have h4 : ((∑ i : Fin n, x i) +
      √(((n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2) / ((n : ℝ) - 1))) / (n : ℝ) ≤ M := by
    rw [div_le_iff₀ hn_pos]
    have hnonneg : 0 ≤ (n : ℝ) * M - ∑ i : Fin n, x i := by
      have := (div_le_iff₀ hn_pos).mp h1
      linarith
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.cast_one, sub_self, div_zero, Real.sqrt_zero, add_zero]
      linarith
    · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : 2 ≤ n := by omega
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      suffices hsq : ((n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2) / ((n : ℝ) - 1) ≤
          ((n : ℝ) * M - ∑ i : Fin n, x i) ^ 2 by
        have := Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
        linarith
      rw [div_le_iff₀ hn1_pos]
      let y : Fin n → ℝ := fun i => M - x i
      have hy_nonneg : ∀ i : Fin n, 0 ≤ y i := fun i => sub_nonneg.mpr (hleM i)
      have hy_sum : ∑ i : Fin n, y i = (n : ℝ) * M - ∑ i : Fin n, x i := by
        simp [y, Finset.sum_sub_distrib]
      have hy_sq : ∑ i : Fin n, y i ^ 2 =
          (n : ℝ) * M ^ 2 - 2 * M * (∑ i : Fin n, x i) + ∑ i : Fin n, x i ^ 2 := by
        have h : ∀ i : Fin n, y i ^ 2 = M ^ 2 - 2 * M * x i + x i ^ 2 := fun i => by dsimp [y]; ring
        simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_sq_le : ∑ i : Fin n, y i ^ 2 ≤ (∑ i : Fin n, y i) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hy_nonneg i)
      have hvar : (n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2 =
          (n : ℝ) * ∑ i : Fin n, y i ^ 2 - (∑ i : Fin n, y i) ^ 2 := by
        rw [hy_sum, hy_sq]
        ring
      rw [hvar, ← hy_sum]
      nlinarith
  exact ⟨h1, h2, h3, h4⟩
