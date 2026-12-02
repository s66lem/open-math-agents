import OMAStatements.S_oeis_a305314

open OMA.S_oeis_a305314

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨Nat.fib_mono (show 1 ≤ 2 * n + 1 by omega), Nat.fib_mono (by omega), ?_⟩
  have inv (k : ℕ) :
      (1 : ℤ) + (Nat.fib (2 * k + 1) : ℤ)^2 + (Nat.fib (2 * k + 3) : ℤ)^2 =
      3 * (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib (2 * k + 3) : ℤ) := by
    induction k with
    | zero => decide
    | succ k ih =>
      let t := 2 * k + 1
      have h₂ : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
      have h₃ : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
      have h₄ : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
      have he : (Nat.fib (t + 4) : ℤ) = 3 * (Nat.fib (t + 2) : ℤ) - Nat.fib t := by
        have hs : Nat.fib (t + 4) + Nat.fib t = 3 * Nat.fib (t + 2) := by omega
        have hs' : (Nat.fib (t + 4) : ℤ) + Nat.fib t = 3 * (Nat.fib (t + 2) : ℤ) := by exact_mod_cast hs
        omega
      rw [show 2 * (k + 1) + 1 = t + 2 by dsimp [t]; omega,
        show 2 * (k + 1) + 3 = t + 4 by dsimp [t]; omega, he]
      change (1 : ℤ) + (Nat.fib t : ℤ)^2 + (Nat.fib (t + 2) : ℤ)^2 =
        3 * (Nat.fib t : ℤ) * (Nat.fib (t + 2) : ℤ) at ih
      linear_combination ih
  have he : 1 + Nat.fib (2 * n + 1)^2 + Nat.fib (2 * n + 3)^2 =
      3 * Nat.fib (2 * n + 1) * Nat.fib (2 * n + 3) := by exact_mod_cast inv n
  simpa using he
