import OMAStatements.S_mo_137321
import Mathlib

open Matrix OMA.S_mo_137321

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    simp only [search, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨latticePoint B w, hw⟩
    · rintro ⟨x, hx⟩
      have hxR : (fun j : Fin n => (x j : ℝ)) ∈ realPoints A b := by
        intro i
        have hxi : (A *ᵥ x) i ≤ b i := hx i
        have hcast : ((A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ))) i) = (((A *ᵥ x) i : ℤ) : ℝ) := by
          simp [Matrix.mulVec, dotProduct]
        rw [hcast]
        exact_mod_cast hxi
      have hxb : ∀ j : Fin n, -(B : ℤ) ≤ x j ∧ x j ≤ (B : ℤ) := by
        intro j
        have habs : |(x j : ℝ)| ≤ (B : ℝ) := hB _ hxR j
        rw [abs_le] at habs
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      refine ⟨fun j => ⟨(x j + (B : ℤ)).toNat, by
        have := hxb j
        omega⟩, ?_⟩
      have hlp : latticePoint B (fun j => ⟨(x j + (B : ℤ)).toNat, by have := hxb j; omega⟩) = x := by
        ext j
        simp only [latticePoint]
        have := hxb j
        omega
      rwa [hlp]
  · intro hbd
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)] at hbd
    rcases hbd with ⟨R, hR⟩
    obtain ⟨B, hB⟩ := exists_nat_ge R
    refine ⟨B, fun x hx i => ?_⟩
    have hnorm : ‖x‖ ≤ R := by
      have := hR hx
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact le_trans (le_trans (norm_le_pi_norm x i) hnorm) hB
  · intro B U V hUV hUA hVA hUb x hx i
    have hAx : ∀ j : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) j ≤ (b j : ℝ) := hx
    have h1 : x i ≤ (B : ℝ) := by
      have heq : x i = (U *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i := by
        rw [Matrix.mulVec_mulVec, hUA, Matrix.one_mulVec]
      rw [heq]
      refine le_trans ?_ (hUb i).1
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hAx j) (hUV i j).1
    have h2 : -x i ≤ (B : ℝ) := by
      have heq : -x i = (V *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i := by
        rw [Matrix.mulVec_mulVec, hVA, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
      rw [heq]
      refine le_trans ?_ (hUb i).2
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hAx j) (hUV i j).2
    exact abs_le.mpr ⟨by linarith, h1⟩
