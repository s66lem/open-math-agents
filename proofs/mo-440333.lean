import OMAStatements.S_mo_440333

open OMA.S_mo_440333

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  let f : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hf : (Function.support f).Finite := by
    classical
    simpa [f, Function.support] using (Set.finite_singleton (0 : ℕ))
  have hH : H f = f := by
    funext s
    rw [H, tsum_eq_single 0]
    · simp
    · intro i hi
      have : s + i ≠ 0 := by omega
      simp [f, hi]
  have hI (k : ℕ) : H^[k] f = f := Function.iterate_fixed hH k
  constructor
  · intro h
    have he := h f hf 3 (by omega) 0
    rw [hI, tsum_eq_single 0] at he
    · norm_num [f] at he
    · intro i hi; simp [f, hi]
  · intro h
    have he := h f hf
    rw [hI, hI, hH, tsum_eq_single 0] at he
    · norm_num [f] at he
    · intro i hi; simp [f, hi]
