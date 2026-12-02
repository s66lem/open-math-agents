import OMAStatements.S_mo_462857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := by
  classical
  intro n Ω _ _ alpha weights labels hlaw
  rcases hlaw with ⟨_, _, _, hnew⟩
  unfold OMA.S_mo_462857.expectedArrivalTimeSum OMA.S_mo_462857.arrivalTimeSum
  calc
    ∑ ω : Ω, weights ω * ∑ i : Fin n,
        (if OMA.S_mo_462857.IsNewSpecies (labels ω) i then ((i.val : ℝ) + 1) else 0)
      = ∑ ω : Ω, ∑ i : Fin n,
          weights ω * (if OMA.S_mo_462857.IsNewSpecies (labels ω) i then ((i.val : ℝ) + 1) else 0) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ ω : Ω,
          weights ω * (if OMA.S_mo_462857.IsNewSpecies (labels ω) i then ((i.val : ℝ) + 1) else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ((i.val : ℝ) + 1) *
          ∑ ω : Ω, (if OMA.S_mo_462857.IsNewSpecies (labels ω) i then weights ω else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin n, ((i.val : ℝ) + 1) * (alpha / (alpha + (i.val : ℝ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hnew i]
