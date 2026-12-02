import OMAStatements.S_mo_356279

open OMA.S_mo_356279

theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  refine ⟨(0, 0), (3, 0), (0, 4), by norm_num [area], fun n => ?_⟩
  let u : Fin n → ℝ := fun i => 2 / 3 + ((i.val : ℝ) + 1) / (3 * ((n : ℝ) + 1))
  let v : Fin n → ℝ := fun i => 3 * u i / (12 * u i - 4)
  let t : Fin n → ℝ := fun i => u i * v i
  have hu : ∀ i : Fin n, 2 / 3 < u i ∧ u i < 1 := fun i => by
    have h1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have h2 : (i.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
    have h3 : (0 : ℝ) < 3 * ((n : ℝ) + 1) := by positivity
    constructor
    · simp only [u]; linarith [div_pos h1 h3]
    · simp only [u]
      have : ((i.val : ℝ) + 1) / (3 * ((n : ℝ) + 1)) < 1 / 3 := by
        rw [div_lt_div_iff₀ h3 (by norm_num : (0 : ℝ) < 3)]; linarith
      linarith
  have hv : ∀ i : Fin n, 0 < v i ∧ v i < 1 := fun i => by
    obtain ⟨h1, h2⟩ := hu i
    have hd : 0 < 12 * u i - 4 := by linarith
    exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  refine ⟨t, fun i j hij => ?_, fun i => ?_⟩
  · have hui := hu i; have huj := hu j
    have hdi : 0 < 12 * u i - 4 := by linarith
    have hdj : 0 < 12 * u j - 4 := by linarith
    have hmul : 3 * u i ^ 2 * (12 * u j - 4) = 3 * u j ^ 2 * (12 * u i - 4) := by
      have hi : t i = 3 * u i ^ 2 / (12 * u i - 4) := by simp [t, v]; ring
      have hj : t j = 3 * u j ^ 2 / (12 * u j - 4) := by simp [t, v]; ring
      rw [hi, hj, div_eq_div_iff hdi.ne' hdj.ne'] at hij; exact hij
    have hfac : (u i - u j) * (36 * u i * u j - 12 * (u i + u j)) = 0 := by linarith
    have hpos : 0 < 36 * u i * u j - 12 * (u i + u j) := by nlinarith
    have hueq : u i = u j := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
    have hval : (i.val : ℝ) = (j.val : ℝ) := by
      have h3 : (3 * ((n : ℝ) + 1)) ≠ 0 := by positivity
      simp only [u] at hueq; field_simp [h3] at hueq; linarith
    exact Fin.ext (by exact_mod_cast hval)
  · obtain ⟨hu1, hu2⟩ := hu i; obtain ⟨hv1, hv2⟩ := hv i
    have hd : 12 * u i - 4 ≠ 0 := by linarith
    refine ⟨mul_pos (by linarith) hv1, by nlinarith, u i, v i, by linarith, hu2, hv1, hv2, ?_, ?_⟩
    · simp only [area, t, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, zero_add,
        smul_eq_mul, mul_zero, zero_mul, sub_zero]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ u i * 3 * (v i * 4)),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 * 4)]; ring
    · have hA : sideLength (0, 0) (3, 0) = 3 := by
        convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3) using 1 <;> norm_num [sideLength]
      have hB : sideLength (3, 0) (0, 4) = 5 := by
        convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5) using 1 <;> norm_num [sideLength]
      have hC : sideLength (0, 4) (0, 0) = 4 := by
        convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> norm_num [sideLength]
      have hP : sideLength (0, 0) ((0, 0) + u i • ((3, 0) - (0, 0))) = 3 * u i := by
        simp only [sideLength, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, zero_add,
          smul_eq_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [Real.sqrt_sq (by linarith)]; ring
      have hQ : sideLength (0, 0) ((0, 0) + v i • ((0, 4) - (0, 0))) = 4 * v i := by
        simp only [sideLength, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, zero_add,
          smul_eq_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [Real.sqrt_sq (by linarith)]; ring
      rw [hA, hB, hC, hP, hQ]
      dsimp only [t, v]
      apply mul_right_cancel₀ hd
      have h1 : 3 * u i / (12 * u i - 4) * (12 * u i - 4) = 3 * u i := div_mul_cancel₀ _ hd
      calc (3 * u i + 4 * (3 * u i / (12 * u i - 4))) * (12 * u i - 4)
          = 3 * u i * (12 * u i - 4) + 4 * (3 * u i / (12 * u i - 4) * (12 * u i - 4)) := by ring
        _ = 3 * u i * (12 * u i - 4) + 4 * (3 * u i) := by rw [h1]
        _ = u i * (3 * u i) * (3 + 5 + 4) := by ring
        _ = u i * (3 * u i / (12 * u i - 4) * (12 * u i - 4)) * (3 + 5 + 4) := by rw [h1]
        _ = u i * (3 * u i / (12 * u i - 4)) * (3 + 5 + 4) * (12 * u i - 4) := by ring
