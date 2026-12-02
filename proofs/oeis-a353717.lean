import OMAStatements.S_oeis_a353717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  classical
  intro a _ hbij
  constructor
  · intro n
    have hex : ∃ k, a k = a n := ⟨n, rfl⟩
    have hfind : Nat.find hex = n := hbij.1 (Nat.find_spec hex)
    simp [OMA.S_oeis_a353717.index, hex, hfind]
  · intro n
    have hex : ∃ k, a k = n := hbij.2 n
    have hspec : a (Nat.find hex) = n := Nat.find_spec hex
    simp [OMA.S_oeis_a353717.index, hex, hspec]
