import OMAStatements.S_mo_105478
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  let m : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.mk₂ ℝ
      (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
      (fun x₁ x₂ y => by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
      (fun x y₁ y₂ => by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
  have hcomm : ∀ x y : Fin 2 → ℝ, m x y = m y x := by
    intro x y
    ext i
    fin_cases i <;> simp [m] <;> ring
  have hnodiv : ∀ x y : Fin 2 → ℝ, m x y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    have h0 : x 0 * y 0 - x 1 * y 1 = 0 := congr_fun hxy 0
    have h1 : -(x 0 * y 1 + x 1 * y 0) = 0 := congr_fun hxy 1
    have hsq : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
      nlinarith [sq_nonneg (x 0 * y 0 - x 1 * y 1), sq_nonneg (x 0 * y 1 + x 1 * y 0)]
    rcases mul_eq_zero.mp hsq with hx | hy
    · left
      ext i
      fin_cases i <;> change _ = (0 : ℝ) <;> first | (change x 0 = 0; nlinarith [sq_nonneg (x 1)]) | (change x 1 = 0; nlinarith [sq_nonneg (x 0)]) | (change y 0 = 0; nlinarith [sq_nonneg (y 1)]) | (change y 1 = 0; nlinarith [sq_nonneg (y 0)])
    · right
      ext i
      fin_cases i <;> change _ = (0 : ℝ) <;> first | (change x 0 = 0; nlinarith [sq_nonneg (x 1)]) | (change x 1 = 0; nlinarith [sq_nonneg (x 0)]) | (change y 0 = 0; nlinarith [sq_nonneg (y 1)]) | (change y 1 = 0; nlinarith [sq_nonneg (y 0)])
  have hassoc := (h 2 m hcomm hnodiv).1
  have hbad := hassoc ![1, 0] ![0, 1] ![0, 1]
  have h0 := congr_fun hbad 0
  norm_num [m, LinearMap.mk₂] at h0
