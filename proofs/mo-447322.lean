import OMAStatements.S_mo_447322
import Mathlib

open scoped ContDiff
open Matrix

private lemma contDiff_sqrt_of_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ω f) (hpos : ∀ z, 0 < f z) :
    ContDiff ℝ ω (fun z => Real.sqrt (f z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have h1 : ContDiffAt ℝ ω Real.sqrt (f z) :=
    Real.contDiffAt_sqrt (hpos z).ne'
  exact h1.comp z (hf.contDiffAt)

private lemma posDef_schur {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.PosDef) :
    let a := M 0 0
    let b : Fin m → ℝ := fun i => M 0 i.succ
    let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => M i.succ j.succ - b i * b j / a
    0 < a ∧ S.PosDef := by
  intro a b S
  have ha : 0 < a := by
    have h := hM.dotProduct_mulVec_pos (x := Pi.single 0 1) (by
      intro h0
      have := congrFun h0 0
      simp at this)
    simpa [a, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Pi.single_apply] using h
  refine ⟨ha, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · -- S.IsHermitian (symmetric)
    ext i j
    simp only [S, conjTranspose_apply, of_apply, star_trivial]
    have hsym : M j.succ i.succ = M i.succ j.succ := by
      have := congrFun (congrFun hM.1 i.succ) j.succ
      simpa using this
    rw [hsym]
    ring
  · -- ∀ v ≠ 0, 0 < v ⬝ᵥ S *ᵥ v
    intro v hv
    let w : Fin (m + 1) → ℝ := Fin.cons (-(∑ i : Fin m, b i * v i) / a) v
    have hw : w ≠ 0 := by
      intro hw0
      apply hv
      ext i
      have := congrFun hw0 i.succ
      simpa [w] using this
    have hpos : 0 < w ⬝ᵥ (M *ᵥ w) := by
      simpa only [Pi.star_apply, star_trivial] using hM.dotProduct_mulVec_pos hw
    have hsym_b : ∀ i : Fin m, M i.succ 0 = b i := fun i => by
      have := congrFun (congrFun hM.1 0) i.succ
      simpa [b] using this
    have heq : w ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ (S *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ]
      simp_rw [hsym_b]
      simp only [S, of_apply]
      have h1 : ∑ i : Fin m, v i * (b i * (-(∑ j : Fin m, b j * v j) / a) +
          ∑ j : Fin m, M i.succ j.succ * v j) =
          -(∑ i : Fin m, b i * v i) ^ 2 / a +
          ∑ i : Fin m, ∑ j : Fin m, v i * (M i.succ j.succ * v j) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          have : ∑ i : Fin m, v i * b i = ∑ i : Fin m, b i * v i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this]; ring
        · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have h2 : ∑ i : Fin m, v i * ∑ j : Fin m, (M i.succ j.succ - b i * b j / a) * v j =
          (∑ i : Fin m, ∑ j : Fin m, v i * (M i.succ j.succ * v j)) -
          (∑ i : Fin m, b i * v i) ^ 2 / a := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        · have : ∑ i : Fin m, v i * ∑ j : Fin m, b i * b j / a * v j =
              (∑ i : Fin m, b i * v i) * (∑ j : Fin m, b j * v j) / a := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, sq]
      have h0 : -(∑ i : Fin m, b i * v i) / a *
          (a * (-(∑ i : Fin m, b i * v i) / a) + ∑ j : Fin m, b j * v j) = 0 := by
        field_simp [ha.ne']; ring
      have hM00 : M 0 0 = a := rfl
      have hM0j : ∀ j : Fin m, M 0 j.succ = b j := fun _ => rfl
      simp_rw [hM00, hM0j]
      rw [h0, zero_add, h1, h2]
      ring
    rw [star_trivial]
    rwa [← heq]

theorem OMA.solution : type_of% @OMA.S_mo_447322.main := by
  intro n m
  induction m with
  | zero =>
    intro u H _ _ _
    exact ⟨Fin.elim0, fun k => Fin.elim0 k, fun z => by simp [dotProduct]⟩
  | succ m ih =>
    intro u H hu hH hpos
    let a : (Fin n → ℝ) → ℝ := fun z => H z 0 0
    let b : Fin m → (Fin n → ℝ) → ℝ := fun i z => H z 0 i.succ
    let S : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
      fun z => Matrix.of fun i j => H z i.succ j.succ - b i z * b j z / a z
    have ha_pos : ∀ z, 0 < a z := fun z => (posDef_schur (hpos z)).1
    have hS_pos : ∀ z, (S z).PosDef := fun z => (posDef_schur (hpos z)).2
    have ha_cd : ContDiff ℝ ω a := hH 0 0
    have hS_cd : ∀ i j : Fin m, ContDiff ℝ ω (fun z => S z i j) := by
      intro i j
      exact (hH i.succ j.succ).sub (((hH 0 i.succ).mul (hH 0 j.succ)).div ha_cd (fun z => (ha_pos z).ne'))
    let u' : (Fin n → ℝ) → Fin m → ℝ := fun z i => u z i.succ
    have hu'_cd : ∀ i : Fin m, ContDiff ℝ ω (fun z => u' z i) := fun i => hu i.succ
    obtain ⟨g', hg'_cd, hg'_eq⟩ := ih u' S hu'_cd hS_cd hS_pos
    let g0 : (Fin n → ℝ) → ℝ := fun z =>
      Real.sqrt (a z) * (u z 0 + (∑ i : Fin m, b i z * u z i.succ) / a z)
    have hg0_cd : ContDiff ℝ ω g0 := by
      refine (contDiff_sqrt_of_pos ha_cd ha_pos).mul ?_
      refine (hu 0).add ?_
      refine (ContDiff.sum fun i _ => (hH 0 i.succ).mul (hu i.succ)).div ha_cd (fun z => (ha_pos z).ne')
    refine ⟨Fin.cons g0 g', ?_, ?_⟩
    · intro k
      refine Fin.cases hg0_cd hg'_cd k
    · intro z
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hg'_eq z]
      have hsym_b : ∀ i : Fin m, H z i.succ 0 = b i z := fun i => by
        have := congrFun (congrFun (hpos z).1 0) i.succ
        simpa [b] using this
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, u', S, of_apply]
      simp_rw [hsym_b]
      have hsq : g0 z ^ 2 = a z * (u z 0 + (∑ i : Fin m, b i z * u z i.succ) / a z) ^ 2 := by
        dsimp [g0]
        rw [mul_pow, Real.sq_sqrt (ha_pos z).le]
      rw [hsq]
      have hne : a z ≠ 0 := (ha_pos z).ne'
      have hsum1 : ∑ i : Fin m, u z i.succ * (b i z * u z 0 + ∑ j : Fin m, H z i.succ j.succ * u z j.succ) =
          u z 0 * (∑ i : Fin m, b i z * u z i.succ) +
          ∑ i : Fin m, ∑ j : Fin m, u z i.succ * (H z i.succ j.succ * u z j.succ) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have hsum2 : ∑ i : Fin m, u z i.succ * ∑ j : Fin m, (H z i.succ j.succ - b i z * b j z / a z) * u z j.succ =
          (∑ i : Fin m, ∑ j : Fin m, u z i.succ * (H z i.succ j.succ * u z j.succ)) -
          (∑ i : Fin m, b i z * u z i.succ) ^ 2 / a z := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        · have : ∑ i : Fin m, u z i.succ * ∑ j : Fin m, b i z * b j z / a z * u z j.succ =
              (∑ i : Fin m, b i z * u z i.succ) * (∑ j : Fin m, b j z * u z j.succ) / a z := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, sq]
      have hH00 : H z 0 0 = a z := rfl
      have hH0j : ∀ j : Fin m, H z 0 j.succ = b j z := fun _ => rfl
      simp_rw [hH00, hH0j]
      rw [hsum1, hsum2]
      field_simp [hne]
      ring
