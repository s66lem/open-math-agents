import OMAStatements.S_mo_275093
import Mathlib

open OMA.S_mo_275093 in
theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G h u w
  have hs {a b : V} (p : G.Walk a b) :
      walkSign (fun _ _ => -1) p = (-1 : ℤ) ^ p.length := by
    induction p with
    | nil => rfl
    | cons hadj p ih => simp [walkSign, ih, pow_succ, mul_comm]
  rw [hs]
  exact ((SimpleGraph.two_colorable_iff_forall_loop_even.mp h) u w).neg_one_pow
