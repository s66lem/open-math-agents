import OMAStatements.S_mo_484024
theorem OMA.solution : type_of% @OMA.S_mo_484024.main := by
  intro ε hε
  have he := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id)
    (show 0 < ε / 2 by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨max N 1, ?_⟩
  intro n hn A hA hcard hfree
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnp : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (show 0 < n by omega)
  have hu := hN n hnN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (rothNumberNat n)),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] at hu
  have hl : A.card ≤ rothNumberNat n :=
    hfree.le_rothNumberNat A (fun x hx => Finset.mem_range.mp (hA hx)) rfl
  have hl' : (A.card : ℝ) ≤ rothNumberNat n := by exact_mod_cast hl
  nlinarith [mul_pos hε hnp]
