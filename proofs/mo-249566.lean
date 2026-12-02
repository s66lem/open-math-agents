import OMAStatements.S_mo_249566
import Mathlib

open OMA.S_mo_249566

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  constructor
  · intro x y F G hx hy hF hG
    let δ : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hδ : δ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    constructor
    · rintro ⟨hf, hg⟩
      have hz : G * (G - y ^ 2) = 0 := by linear_combination hg
      have he : G = y ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hG.ne')
      refine ⟨he, ?_⟩
      rw [he] at hf
      have hz : F * (F - 2 * x ^ 2) = x ^ 2 * y ^ 2 := by linear_combination hf
      have hp : 0 < F - 2 * x ^ 2 := by
        have hn : 0 < F * (F - 2 * x ^ 2) := by rw [hz]; positivity
        exact pos_of_mul_pos_right hn hF.le
      have hq : 0 ≤ F / x - x := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ hx).mpr
        nlinarith
      have heq : (F / x - x) ^ 2 = x ^ 2 + y ^ 2 := by
        field_simp [hx.ne']
        linear_combination hf
      have hroot : F / x - x = δ := by
        change F / x - x = Real.sqrt (x ^ 2 + y ^ 2)
        rw [← heq, Real.sqrt_sq hq]
      change F = x * (x + δ)
      field_simp [hx.ne'] at hroot
      linear_combination hroot
    · rintro ⟨rfl, rfl⟩
      constructor
      · change (x * (x + δ)) ^ 2 = x ^ 2 * (2 * (x * (x + δ)) + y ^ 2)
        linear_combination x ^ 2 * hδ
      · ring
  · intro h
    let p : ℝ × ℝ := (2 / 3, 1 / 2)
    let q : ℝ × ℝ := (70 / 99, 1 / 70)
    have hp : fSol p = 1 := by
      have hs : Real.sqrt ((2 / 3 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 5 / 6 := by
        calc
          _ = Real.sqrt ((5 / 6 : ℝ) ^ 2) := by congr 1 <;> norm_num
          _ = _ := Real.sqrt_sq (by norm_num)
      norm_num [fSol, p, hs]
    have hq : fSol q = 1 := by
      have hs : Real.sqrt ((70 / 99 : ℝ) ^ 2 + (1 / 70 : ℝ) ^ 2) = 4901 / 6930 := by
        calc
          _ = Real.sqrt ((4901 / 6930 : ℝ) ^ 2) := by congr 1 <;> norm_num
          _ = _ := Real.sqrt_sq (by norm_num)
      norm_num [fSol, q, hs]
    have h2 := (quasiconcaveOn_iff_min_le.mp h).2
    have hm := h2 (x := p) (by norm_num [p, Set.mem_prod]) (y := q) (by norm_num [q, Set.mem_prod])
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [hp, hq, min_self] at hm
    have hs : Real.sqrt (((1 / 2 : ℝ) * (2 / 3) + (1 / 2) * (70 / 99)) ^ 2 +
        ((1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 70)) ^ 2) < 3 / 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hm' : (1 : ℝ) ≤ ((1 / 2 : ℝ) * (2 / 3) + (1 / 2) * (70 / 99)) *
        (((1 / 2 : ℝ) * (2 / 3) + (1 / 2) * (70 / 99)) +
          Real.sqrt (((1 / 2 : ℝ) * (2 / 3) + (1 / 2) * (70 / 99)) ^ 2 +
            ((1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 70)) ^ 2)) := by
      simpa [fSol, p, q, Prod.smul_mk, smul_eq_mul] using hm
    norm_num at hs hm'
    linarith
