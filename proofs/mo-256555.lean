import OMAStatements.S_mo_256555
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256555.main) := by
  intro h
  have hbad := h (1 / 4) (by norm_num) (by norm_num) 1 {0} ∅
  have hne : ({0} : Finset (Fin 1)) ≠ ∅ := Finset.singleton_ne_empty 0
  rw [if_neg hne] at hbad
  have hlhs : OMA.S_mo_256555.inner (1 / 4) (OMA.S_mo_256555.parity ({0} : Finset (Fin 1)))
      (OMA.S_mo_256555.parity (∅ : Finset (Fin 1))) = 1 / 2 := by
    unfold OMA.S_mo_256555.inner OMA.S_mo_256555.parity
    have heq :
        (∑ x : Fin 1 → Bool,
          (∏ i : Fin 1, if x i = true then (1 / 4 : ℝ) else 1 - 1 / 4) *
            (-1 : ℝ) ^ (({0} : Finset (Fin 1)).filter fun i => x i = true).card *
            (-1 : ℝ) ^ ((∅ : Finset (Fin 1)).filter fun i => x i = true).card) =
        ∑ b : Bool,
          (if b = true then (1 / 4 : ℝ) else 1 - 1 / 4) *
            (-1 : ℝ) ^ (({0} : Finset (Fin 1)).filter fun _ => b = true).card := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
      simp [Finset.prod_unique, Finset.filter_singleton]
    rw [heq, Fintype.sum_bool]
    simp [Finset.filter_singleton]
    norm_num
  rw [hlhs] at hbad
  norm_num at hbad
