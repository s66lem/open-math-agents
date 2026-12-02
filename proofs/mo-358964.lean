import OMAStatements.S_mo_358964
import Mathlib

open OMA.S_mo_358964

theorem OMA.solution : type_of% @OMA.S_mo_358964.main := by
  intro xf yf a ha hlt x y
  set r1 := Real.sqrt (x ^ 2 + y ^ 2)
  set r2 := Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2)
  have hr1 : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr2 : 0 ≤ r2 := Real.sqrt_nonneg _
  have hs1 : r1 ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : r2 ^ 2 = (x - xf) ^ 2 + (y - yf) ^ 2 := Real.sq_sqrt (by positivity)
  have hP : P xf yf x y a = -(r1 + r2 - 2 * a) * (r1 + r2 + 2 * a) *
      (r1 - r2 - 2 * a) * (r1 - r2 + 2 * a) := by
    have h1 : P xf yf x y a = 16 * a ^ 2 * r1 ^ 2 - (4 * a ^ 2 + r1 ^ 2 - r2 ^ 2) ^ 2 := by
      simp only [P, hs1, hs2]; ring
    rw [h1]; ring
  have htri : (r1 - r2) ^ 2 ≤ xf ^ 2 + yf ^ 2 := by
    have hcs : (x * (x - xf) + y * (y - yf)) ^ 2 ≤ r1 ^ 2 * r2 ^ 2 := by
      rw [hs1, hs2]; nlinarith [sq_nonneg (x * (y - yf) - y * (x - xf))]
    have hprod : x * (x - xf) + y * (y - yf) ≤ r1 * r2 := by
      by_contra h; nlinarith [mul_nonneg hr1 hr2]
    nlinarith [hs1, hs2]
  have h3 : r1 - r2 - 2 * a ≠ 0 := by nlinarith
  have h4 : r1 - r2 + 2 * a ≠ 0 := by nlinarith
  have h2 : r1 + r2 + 2 * a ≠ 0 := by linarith
  rw [hP]; constructor
  · intro h
    simp only [mul_eq_zero, neg_eq_zero] at h
    rcases h with ((h | h) | h) | h
    · linarith
    · exact absurd h h2
    · exact absurd h h3
    · exact absurd h h4
  · intro h; rw [show r1 + r2 - 2 * a = 0 by linarith]; ring
