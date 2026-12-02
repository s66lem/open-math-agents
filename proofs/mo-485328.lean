import OMAStatements.S_mo_485328
import Mathlib

open OMA.S_mo_485328 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  intro h
  classical
  let G : Graph Unit := {((), ())}
  obtain ⟨N, _, hN⟩ := h ℝ Unit 1 one_ne_zero
  have hmem : -Finsupp.single G (1 : ℝ) ∈ relations ℝ Unit := by
    apply Submodule.subset_span
    refine ⟨G, G, ?_⟩
    have hu : joinG G G = G := by
      unfold joinG
      ext e
      simp
    rw [hu, sub_self, zero_sub]
  have hz : gen ℝ G = 0 := by
    rw [gen, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa only [neg_neg] using (relations ℝ Unit).neg_mem hmem
  have hw := hN G
  rw [hz, map_zero] at hw
  norm_num [weight, deg, G] at hw
