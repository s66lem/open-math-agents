import OMAStatements.S_mo_130638
import Mathlib

private lemma agm_magm_inv (β : ℝ) (hβ : 1 < β) :
    ∀ n : ℕ,
      0 < (OMA.S_mo_130638.agm β n).1 ∧
      0 < (OMA.S_mo_130638.agm β n).2 ∧
      (OMA.S_mo_130638.magm β n).1 - (OMA.S_mo_130638.magm β n).2.2 =
        2 ^ n * (OMA.S_mo_130638.agm β n).1 ^ 2 ∧
      (OMA.S_mo_130638.magm β n).2.1 - (OMA.S_mo_130638.magm β n).2.2 =
        2 ^ n * (OMA.S_mo_130638.agm β n).2 ^ 2 := by
  intro n
  induction n with
  | zero =>
    simp [OMA.S_mo_130638.agm, OMA.S_mo_130638.magm]
    linarith
  | succ n ih =>
    rcases ih with ⟨ha, hb, hx, hy⟩
    set a := (OMA.S_mo_130638.agm β n).1
    set b := (OMA.S_mo_130638.agm β n).2
    set x := (OMA.S_mo_130638.magm β n).1
    set y := (OMA.S_mo_130638.magm β n).2.1
    set z := (OMA.S_mo_130638.magm β n).2.2
    have hsqrt : Real.sqrt ((x - z) * (y - z)) = 2 ^ n * (a * b) := by
      rw [hx, hy]
      have hprod : 2 ^ n * a ^ 2 * (2 ^ n * b ^ 2) = (2 ^ n * (a * b)) ^ 2 := by ring
      rw [hprod, Real.sqrt_sq (by positivity)]
    simp only [OMA.S_mo_130638.agm, OMA.S_mo_130638.magm]
    refine ⟨by linarith, Real.sqrt_pos.2 (mul_pos ha hb), ?_, ?_⟩
    · rw [hsqrt]
      have : (x + y) / 2 - (z - 2 ^ n * (a * b)) =
          ((x - z) + (y - z)) / 2 + 2 ^ n * (a * b) := by ring
      rw [this, hx, hy]
      ring
    · rw [hsqrt, Real.sq_sqrt (mul_pos ha hb).le]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero => simp [OMA.S_mo_130638.magm]
  | succ n ih =>
    rcases agm_magm_inv β hβ n with ⟨_, _, hx, hy⟩
    rw [Finset.sum_range_succ]
    simp only [OMA.S_mo_130638.magm]
    have hxy : (OMA.S_mo_130638.magm β n).1 - (OMA.S_mo_130638.magm β n).2.1 =
        2 ^ n * ((OMA.S_mo_130638.agm β n).1 ^ 2 - (OMA.S_mo_130638.agm β n).2 ^ 2) := by
      linarith
    linarith
