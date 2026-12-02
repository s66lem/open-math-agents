import OMAStatements.S_mo_396643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      unfold OMA.S_mo_396643.k1
      positivity
    · intro a b _ _
      unfold OMA.S_mo_396643.k1
      rw [Nat.gcd_comm, add_comm]
    · intro a b ha hb
      unfold OMA.S_mo_396643.k1
      rw [Nat.gcd_self]
      have hle1 : (Nat.gcd a b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_left b ha)
      have hle2 : (Nat.gcd a b : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_right a hb)
      have hpos : (0 : ℝ) < (a : ℝ) + b := by positivity
      have ha' : (0 : ℝ) < (a : ℝ) + a := by positivity
      rw [div_le_div_iff₀ hpos ha']
      nlinarith
    · intro a b ha hb
      unfold OMA.S_mo_396643.k1
      rw [Nat.gcd_self]
      have hpos : (0 : ℝ) < (a : ℝ) + b := by positivity
      have ha' : (0 : ℝ) < (a : ℝ) + a := by positivity
      constructor
      · intro h
        rw [div_eq_div_iff hpos.ne' ha'.ne'] at h
        have hle1 : (Nat.gcd a b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_left b ha)
        have hle2 : (Nat.gcd a b : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_right a hb)
        have h1 : (Nat.gcd a b : ℝ) = (a : ℝ) := by nlinarith
        have h2 : (Nat.gcd a b : ℝ) = (b : ℝ) := by nlinarith
        exact Nat.cast_injective (h1.symm.trans h2)
      · intro h; subst b; simp
    · intro a ha
      unfold OMA.S_mo_396643.k1
      rw [Nat.gcd_self]
      have ha' : (a : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · intro a b c _ _ hc
      unfold OMA.S_mo_396643.k1
      rw [Nat.gcd_mul_right]
      push_cast
      have hc' : (c : ℝ) ≠ 0 := by positivity
      field_simp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      unfold OMA.S_mo_396643.k2
      positivity
    · intro a b _ _
      unfold OMA.S_mo_396643.k2
      rw [Nat.gcd_comm, mul_comm]
    · intro a b ha hb
      unfold OMA.S_mo_396643.k2
      rw [Nat.gcd_self]
      have hle1 : (Nat.gcd a b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_left b ha)
      have hle2 : (Nat.gcd a b : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_right a hb)
      have hpos : (0 : ℝ) < (a : ℝ) * b := by positivity
      have ha' : (0 : ℝ) < (a : ℝ) * a := by positivity
      rw [div_le_div_iff₀ hpos ha']
      have hg0 : (0 : ℝ) ≤ Nat.gcd a b := by positivity
      have hprod := mul_le_mul hle1 hle2 hg0 (show (0 : ℝ) ≤ a by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hprod ha'.le]
    · intro a b ha hb
      unfold OMA.S_mo_396643.k2
      rw [Nat.gcd_self]
      have hpos : (0 : ℝ) < (a : ℝ) * b := by positivity
      have ha' : (0 : ℝ) < (a : ℝ) * a := by positivity
      constructor
      · intro h
        rw [div_eq_div_iff hpos.ne' ha'.ne'] at h
        have hle1 : (Nat.gcd a b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_left b ha)
        have hle2 : (Nat.gcd a b : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.gcd_le_right a hb)
        have hge0 : (0 : ℝ) ≤ (Nat.gcd a b : ℝ) := Nat.cast_nonneg _
        have hsq : (Nat.gcd a b : ℝ) ^ 2 = (a : ℝ) * b := by
          apply mul_right_cancel₀ ha'.ne'
          linear_combination h
        have ha0 : (0 : ℝ) < a := by positivity
        have hb0 : (0 : ℝ) < b := by positivity
        have h1 : (Nat.gcd a b : ℝ) = (a : ℝ) := by
          by_contra hne
          have hlt := lt_of_le_of_ne hle1 hne
          nlinarith [mul_lt_mul_of_pos_right hlt hb0, mul_le_mul_of_nonneg_left hle2 hge0]
        have h2 : (Nat.gcd a b : ℝ) = (b : ℝ) := by
          by_contra hne
          have hlt := lt_of_le_of_ne hle2 hne
          nlinarith [mul_lt_mul_of_pos_left hlt ha0, mul_le_mul_of_nonneg_right hle1 hge0]
        exact Nat.cast_injective (h1.symm.trans h2)
      · intro h; subst b; simp
    · intro a ha
      unfold OMA.S_mo_396643.k2
      rw [Nat.gcd_self]
      have ha' : (a : ℝ) ≠ 0 := by positivity
      field_simp
    · intro a b c _ _ hc
      unfold OMA.S_mo_396643.k2
      rw [Nat.gcd_mul_right]
      push_cast
      have hc' : (c : ℝ) ≠ 0 := by positivity
      field_simp
