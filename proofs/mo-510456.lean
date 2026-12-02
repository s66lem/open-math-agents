import OMAStatements.S_mo_510456
import Mathlib

open OMA.S_mo_510456

private lemma digits10_lt_100 {n : ℕ} (h10 : 10 ≤ n) (h100 : n < 100) :
    Nat.digits 10 n = [n % 10, n / 10] := by
  rw [Nat.digits_def' (by omega) (by omega),
    Nat.digits_of_lt 10 (n / 10) (by omega) (by omega)]

private lemma not_mem_digits10_of_lt_10 {d j : ℕ} (hj1 : 1 ≤ j) (hj5 : j < 5) (hne : d ≠ j * 2) :
    d ∉ Nat.digits 10 (j * 2) := by
  rw [Nat.digits_of_lt 10 (j * 2) (by omega) (by omega)]
  simp [hne]

private lemma not_mem_digits10_odd {d j : ℕ} (hodd : d % 2 = 1) (hj1 : 1 ≤ j) (hbound : j * 2 < 10 * d)
    (h100 : j * 2 < 100) : d ∉ Nat.digits 10 (j * 2) := by
  by_cases h10 : j * 2 < 10
  · rw [Nat.digits_of_lt 10 (j * 2) (by omega) h10]
    simp only [List.mem_singleton]
    omega
  · rw [digits10_lt_100 (by omega) h100]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_510456.main := by
  have h0 : FirstAt 10 2 0 5 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits10_lt_100 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj5⟩
      exact not_mem_digits10_of_lt_10 hj1 hj5 (by omega)
  have h1 : FirstAt 10 2 1 5 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits10_lt_100 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj5⟩
      exact not_mem_digits10_of_lt_10 hj1 hj5 (by omega)
  have h2 : FirstAt 10 2 2 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.digits_of_lt 10 2 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩; omega
  have h3 : FirstAt 10 2 3 15 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits10_lt_100 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj15⟩
      exact not_mem_digits10_odd (by omega) hj1 (by omega) (by omega)
  have h4 : FirstAt 10 2 4 2 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.digits_of_lt 10 4 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
      exact not_mem_digits10_of_lt_10 hj1 (by omega) (by omega)
  have h5 : FirstAt 10 2 5 25 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits10_lt_100 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj25⟩
      exact not_mem_digits10_odd (by omega) hj1 (by omega) (by omega)
  have h6 : FirstAt 10 2 6 3 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.digits_of_lt 10 6 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj3⟩
      exact not_mem_digits10_of_lt_10 hj1 (by omega) (by omega)
  have h7 : FirstAt 10 2 7 35 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits10_lt_100 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj35⟩
      exact not_mem_digits10_odd (by omega) hj1 (by omega) (by omega)
  have h8 : FirstAt 10 2 8 4 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.digits_of_lt 10 8 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj4⟩
      exact not_mem_digits10_of_lt_10 hj1 (by omega) (by omega)
  have h9 : FirstAt 10 2 9 45 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits10_lt_100 (by omega) (by omega)]; simp
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hj45⟩
      exact not_mem_digits10_odd (by omega) hj1 (by omega) (by omega)
  refine ⟨h0, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro d hd
  have hd10 : d < 10 := Finset.mem_range.mp hd
  interval_cases d
  · exact ⟨5, by simp, h0⟩
  · exact ⟨5, by simp, h1⟩
  · exact ⟨1, by simp, h2⟩
  · exact ⟨15, by simp, h3⟩
  · exact ⟨2, by simp, h4⟩
  · exact ⟨25, by simp, h5⟩
  · exact ⟨3, by simp, h6⟩
  · exact ⟨35, by simp, h7⟩
  · exact ⟨4, by simp, h8⟩
  · exact ⟨45, by simp, h9⟩
