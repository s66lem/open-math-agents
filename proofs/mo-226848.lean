import OMAStatements.S_mo_226848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  refine ⟨?_, ?_⟩
  · intro x y z _ _ _ hdvd
    set d : ℕ := Int.gcd (x + y) z
    have hd1 : (d : ℤ) ∣ x + y := Int.gcd_dvd_left (x + y) z
    have hd2 : (d : ℤ) ∣ z := Int.gcd_dvd_right (x + y) z
    have hd3 : (d : ℤ) ∣ x + y + z := dvd_add hd1 hd2
    have hd4 : (d : ℤ) ∣ 1 - x * y * z := dvd_trans hd3 hdvd
    have hd5 : (d : ℤ) ∣ x * y * z := dvd_mul_of_dvd_right hd2 (x * y)
    have hd6 : (d : ℤ) ∣ 1 := by
      have h := dvd_add hd4 hd5
      simpa using h
    have hd6' : d ∣ 1 := by exact_mod_cast hd6
    exact Nat.eq_one_of_dvd_one hd6'
  · intro y z
    refine ⟨1 - y * z, ?_⟩
    ring
