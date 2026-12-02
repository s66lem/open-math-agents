import OMAStatements.S_mo_507875
import Mathlib

open OMA.S_mo_507875 in
theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  classical
  intro n a b c d x y hdet hx hy
  let X := fun i => c * x i + d
  let Y := fun i => c * y i + d
  have hX : (∏ i, X i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hY : (∏ i, Y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  have key (i j : Fin n) :
      mob a b c d (x i) - mob a b c d (y j) = (x i - y j)/(X i * Y j) := by
    unfold mob X Y
    rw [div_sub_div _ _ (hx i) (hy j)]
    congr 1
    linear_combination (x i - y j) * hdet
  unfold Harmonic
  simp_rw [key, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hp (σ : Equiv.Perm (Fin n)) : (∏ i, Y (σ i)) = ∏ i, Y i :=
    Equiv.prod_comp σ Y
  simp_rw [hp, div_eq_mul_inv, ← Finset.sum_mul, mul_eq_zero,
    inv_eq_zero, mul_ne_zero hX hY, or_false]
