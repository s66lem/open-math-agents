import OMAStatements.S_mo_488458

open scoped ContDiff

private lemma stirling_iter (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∀ (n : ℕ) (x : ℝ),
      ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) x =
        ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    have hfun : ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) =
        fun t => ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t :=
      funext ih
    rw [hfun]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun t => (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t)
          ((Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x + x ^ k * iteratedDeriv (k + 1) f x)) x := by
      intro k _
      have hd1 : HasDerivAt (fun t : ℝ => (Nat.stirlingSecond n k : ℝ) * t ^ k)
          ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1))) x :=
        (hasDerivAt_pow k x).const_mul _
      have hd2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
        rw [iteratedDeriv_succ]
        have hk : (k : ℕ∞ω) < ((⊤ : ℕ∞) : ℕ∞ω) := by
          exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
        exact (hf.differentiable_iteratedDeriv k hk).differentiableAt.hasDerivAt
      have hmul := hd1.mul hd2
      have hring :
          (Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * iteratedDeriv k f x +
            (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv (k + 1) f x =
          (Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x + x ^ k * iteratedDeriv (k + 1) f x) := by
        ring
      rw [← hring]
      exact hmul
    have hsum_deriv : HasDerivAt
        (fun t => ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t)
        (∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x + x ^ k * iteratedDeriv (k + 1) f x)) x := by
      have he : (∑ k ∈ Finset.range (n + 1),
          fun t => (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t) =
          (fun t => ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t) := by
        funext t
        exact Finset.sum_apply _ _ _
      rw [← he]
      exact HasDerivAt.sum hterm
    rw [hsum_deriv.deriv, Finset.mul_sum]
    have hrewrite :
        ∑ k ∈ Finset.range (n + 1),
          x * ((Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x + x ^ k * iteratedDeriv (k + 1) f x)) =
        (∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x) +
        (∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      cases k with
      | zero => simp; ring
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hrewrite]
    rw [Finset.sum_range_succ'
      (fun k => (Nat.stirlingSecond (n + 1) k : ℝ) * x ^ k * iteratedDeriv k f x) (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ'
      (fun k => (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x) n]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ
      (fun k => (Nat.stirlingSecond n k : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x) n]
    rw [Finset.sum_range_succ
      (fun k => (Nat.stirlingSecond (n + 1) (k + 1) : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x) n]
    simp only [Nat.stirlingSecond_self]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n x
  exact stirling_iter f hf n x
