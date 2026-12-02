import OMAStatements.S_arxiv_2609_16677
import Mathlib

open OMA.S_arxiv_2609_16677

private lemma hasDerivAt_neg_x_mul_v_div_rpow (m x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun v : ℝ => -x * v / v ^ m) (-(1 - m) * x / y ^ m) y := by
  have h1 : HasDerivAt (fun v : ℝ => -x * v ^ (1 - m)) (-x * ((1 - m) * y ^ (1 - m - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (-x)
  have hEq : (fun v : ℝ => -x * v / v ^ m) =ᶠ[nhds y] (fun v : ℝ => -x * v ^ (1 - m)) := by
    filter_upwards [lt_mem_nhds hy] with v hv
    rw [mul_div_assoc, Real.rpow_sub hv, Real.rpow_one]
  have h2 := h1.congr_of_eventuallyEq hEq
  apply h2.congr_deriv
  rw [show (1 - m - 1 : ℝ) = -m by ring, Real.rpow_neg hy.le]
  simp only [div_eq_mul_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_16677.main := by
  intro m Φ hdiff
  constructor
  · constructor
    · intro hdiv
      refine ⟨fun y => Φ 0 y, fun x y hy => ?_⟩
      let g : ℝ → ℝ := fun u => Φ u y - (1 - m) / 2 * u ^ 2
      have hdg : ∀ u : ℝ, deriv g u = 0 := by
        intro u
        have hdivu := hdiv u y hy
        unfold weightedDivergence at hdivu
        have hderiv2 : deriv (fun v => -u * v / v ^ m) y = -(1 - m) * u / y ^ m :=
          (hasDerivAt_neg_x_mul_v_div_rpow m u y hy).deriv
        have hderiv1 : deriv (fun t => Φ t y / y ^ m) u = deriv (fun t => Φ t y) u / y ^ m := by
          have hd : HasDerivAt (fun t => Φ t y) (deriv (fun t => Φ t y) u) u :=
            (hdiff y hy u).hasDerivAt
          exact (hd.div_const (y ^ m)).deriv
        rw [hderiv1, hderiv2] at hdivu
        have hym : (0 : ℝ) < y ^ m := Real.rpow_pos_of_pos hy m
        have hΦu : deriv (fun t => Φ t y) u = (1 - m) * u := by
          have : (deriv (fun t => Φ t y) u + -(1 - m) * u) / y ^ m = 0 := by
            rw [add_div]
            exact hdivu
          have hnum := (div_eq_zero_iff.mp this).resolve_right hym.ne'
          linarith
        have hgd : HasDerivAt g (deriv (fun t => Φ t y) u - (1 - m) * u) u := by
          have h1 : HasDerivAt (fun t => Φ t y) (deriv (fun t => Φ t y) u) u :=
            (hdiff y hy u).hasDerivAt
          have h2 : HasDerivAt (fun t => (1 - m) / 2 * t ^ 2) ((1 - m) / 2 * (2 * u ^ (2 - 1))) u :=
            (hasDerivAt_pow 2 u).const_mul ((1 - m) / 2)
          apply (h1.sub h2).congr_deriv
          norm_num <;> ring
        rw [hgd.deriv, hΦu, sub_self]
      have hconst := is_const_of_deriv_eq_zero (fun u =>
        (hdiff y hy u).sub (((differentiable_pow 2).const_mul ((1 - m) / 2)) u)) hdg x 0
      change Φ x y - (1 - m) / 2 * x ^ 2 = Φ 0 y - (1 - m) / 2 * 0 ^ 2 at hconst
      norm_num at hconst
      linarith
    · rintro ⟨ψ, hψ⟩ x y hy
      unfold weightedDivergence
      have hderiv2 : deriv (fun v => -x * v / v ^ m) y = -(1 - m) * x / y ^ m :=
        (hasDerivAt_neg_x_mul_v_div_rpow m x y hy).deriv
      have hderiv1 : deriv (fun u => Φ u y / y ^ m) x = (1 - m) * x / y ^ m := by
        have hfun : (fun u => Φ u y / y ^ m) = fun u => ((1 - m) / 2 * u ^ 2 + ψ y) / y ^ m := by
          funext u; rw [hψ u y hy]
        rw [hfun]
        have hd : HasDerivAt (fun u => ((1 - m) / 2 * u ^ 2 + ψ y) / y ^ m)
            (((1 - m) / 2 * (2 * x ^ (2 - 1)) + 0) / y ^ m) x :=
          (((hasDerivAt_pow 2 x).const_mul ((1 - m) / 2)).add (hasDerivAt_const x (ψ y))).div_const (y ^ m)
        rw [hd.deriv]
        ring
      rw [hderiv1, hderiv2]
      ring
  · intro ψ hψ x y hy
    dsimp only
    constructor
    · have h1 : HasDerivAt (fun u => u ^ 2 / 2 * y ^ (1 - m))
          ((2 * x ^ (2 - 1)) / 2 * y ^ (1 - m)) x :=
        ((hasDerivAt_pow 2 x).div_const 2).mul_const (y ^ (1 - m))
      have h2 : HasDerivAt (fun _ : ℝ => ∫ s in (1 : ℝ)..y, ψ s * s ^ (-m)) 0 x :=
        hasDerivAt_const x _
      apply (h1.add h2).congr_deriv
      rw [Real.rpow_sub hy, Real.rpow_one]
      norm_num <;> ring
    · have h1 : HasDerivAt (fun v => x ^ 2 / 2 * v ^ (1 - m))
          (x ^ 2 / 2 * ((1 - m) * y ^ (1 - m - 1))) y :=
        (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (x ^ 2 / 2)
      have hcont : ContinuousOn (fun s => ψ s * s ^ (-m)) (Set.Ioi 0) := by
        refine hψ.mul ?_
        intro s hs
        exact (Real.continuousAt_rpow_const s (-m) (Or.inl (Set.mem_Ioi.mp hs).ne')).continuousWithinAt
      have hint : IntervalIntegrable (fun s => ψ s * s ^ (-m)) MeasureTheory.volume 1 y := by
        apply ContinuousOn.intervalIntegrable
        refine hcont.mono ?_
        intro s hs
        rw [Set.mem_Ioi]
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1s, _⟩ | ⟨hys, _⟩ <;> linarith
      have hstr : ContinuousAt (fun s => ψ s * s ^ (-m)) y :=
        hcont.continuousAt (Ioi_mem_nhds hy)
      have h2 : HasDerivAt (fun v => ∫ s in (1 : ℝ)..v, ψ s * s ^ (-m)) (ψ y * y ^ (-m)) y :=
        intervalIntegral.integral_hasDerivAt_right hint
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont y hy) hstr
      apply (h1.add h2).congr_deriv
      rw [show (1 - m - 1 : ℝ) = -m by ring, Real.rpow_neg hy.le]
      simp only [div_eq_mul_inv]
      ring
