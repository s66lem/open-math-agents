import OMAStatements.S_mo_43552

open OMA.S_mo_43552

private theorem abs_bound (x y : ℝ) (hy : 0 ≤ y) (h : x^2 ≤ y^2) : |x| ≤ y :=
  (sq_le_sq₀ (abs_nonneg x) hy).mp (by simpa only [sq_abs] using h)

theorem OMA.solution : type_of% @OMA.S_mo_43552.main := by
  classical
  intro R r hr hR p d hd ray
  have hRp : 0 < R := hr.trans hR
  have hpoly : quartic R r p d ≠ 0 := by
    intro he
    have hz := congrArg (fun f : Polynomial ℝ => f.coeff 4) he
    have hcoeff : (quartic R r p d).coeff 4 = dot d d ^ 2 := by
      simp only [quartic, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] <;> norm_num
    exact (pow_ne_zero 2 hd.ne') (hcoeff.symm.trans (hz.trans (Polynomial.coeff_zero 4)))
  ext t
  let q := atParam p d t
  let ρ := Real.sqrt (q.x ^ 2 + q.y ^ 2)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ^2 = q.x^2 + q.y^2 := Real.sq_sqrt (by positivity)
  let w := dot q q + R^2 - r^2
  have hw : 0 < w := by
    dsimp [w, dot]
    nlinarith only [sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z,
      mul_pos (sub_pos.mpr hR) (add_pos hRp hr)]
  have hEval : (quartic R r p d).eval t = w^2 - (2*R*ρ)^2 := calc
    _ = w^2 - 4*R^2*(q.x^2 + q.y^2) := by
      simp only [quartic, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      dsimp [w, q, dot, atParam]
      ring
    _ = _ := by rw [← hρsq]; ring
  have hRoot : (quartic R r p d).eval t = 0 ↔ onTorus R r q := by
    rw [hEval]
    change w^2 - (2*R*ρ)^2 = 0 ↔ (ρ-R)^2 + q.z^2 = r^2
    constructor
    · intro he
      have hp : (w-2*R*ρ)*(w+2*R*ρ) = 0 := by linear_combination he
      have hsum : 0 < w+2*R*ρ := by positivity
      have hlin := (mul_eq_zero.mp hp).resolve_right (ne_of_gt hsum)
      dsimp [w, dot] at hlin
      nlinarith only [hlin, hρsq]
    · intro he
      have hlin : w = 2*R*ρ := by
        dsimp [w, dot]
        nlinarith only [he, hρsq]
      rw [hlin, sub_self]
  have necessary (ht : onTorus R r q) : mayHit R r p d := by
    change (ρ-R)^2 + q.z^2 = r^2 at ht
    have hz : |q.z| ≤ r :=
      abs_bound q.z r hr.le (by nlinarith only [ht, sq_nonneg (ρ-R)])
    have hρ' : ρ ≤ R+r := by
      have h := abs_bound (ρ-R) r hr.le (by nlinarith only [ht, sq_nonneg q.z])
      linarith [(abs_le.mp h).2]
    have hq : dot q q ≤ (R+r)^2 := by
      dsimp [dot]
      nlinarith only [ht, hρsq, mul_nonneg hRp.le (sub_nonneg.mpr hρ')]
    let a := dot d d
    let b := dot p d
    let disc := b^2 - a*(dot p p - (R+r)^2)
    have he : disc - (a*t+b)^2 = a*((R+r)^2 - dot q q) := by
      dsimp [disc, a, b, q, atParam, dot]
      ring
    have hsq : (a*t+b)^2 ≤ disc :=
      sub_nonneg.mp (he.symm ▸ mul_nonneg hd.le (sub_nonneg.mpr hq))
    have hdisc : 0 ≤ disc := (sq_nonneg (a*t+b)).trans hsq
    have habs : |a*t+b| ≤ Real.sqrt disc :=
      abs_bound _ _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hdisc]; exact hsq)
    change 0 ≤ disc ∧ |a * p.z - b * d.z| ≤ a * r + |d.z| * Real.sqrt disc
    refine ⟨hdisc, ?_⟩
    calc
      |a*p.z-b*d.z| = |a*q.z + -((a*t+b)*d.z)| := by congr 1; dsimp [q, atParam]; ring
      _ ≤ |a*q.z| + |-((a*t+b)*d.z)| := abs_add_le _ _
      _ ≤ a * r + |d.z| * Real.sqrt disc := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (show 0 < a from hd), mul_comm |a * t + b|]
        exact add_le_add (mul_le_mul_of_nonneg_left hz hd.le)
          (mul_le_mul_of_nonneg_left habs (abs_nonneg _))
  change t ∈ hits R r p d ray ↔ onTorus R r q ∧ (ray = true → 0 ≤ t)
  by_cases hm : mayHit R r p d
  · simp only [hits, if_pos hm, Set.mem_setOf_eq, Polynomial.mem_roots hpoly,
      Polynomial.IsRoot.def, hRoot]
  · rw [hits, if_neg hm]
    change False ↔ onTorus R r q ∧ (ray = true → 0 ≤ t)
    exact ⟨False.elim, fun h => hm (necessary h.1)⟩
