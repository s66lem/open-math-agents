import OMAStatements.S_mo_209793

theorem OMA.solution : type_of% @OMA.S_mo_209793.main := by
  have hcmul : ∀ (c : ℝ) (h : ℝ → ℝ) (t : ℝ), deriv (fun v => c * h v) t = c * deriv h t := by
    intro c h t
    by_cases hc : c = 0
    · subst hc; simp
    · by_cases hd : DifferentiableAt ℝ h t
      · exact deriv_const_mul c hd
      · have hnd : ¬ DifferentiableAt ℝ (fun v => c * h v) t := by
          intro h'
          apply hd
          have h'' := h'.const_mul c⁻¹
          have heq : (fun v => c⁻¹ * (c * h v)) = h := by
            funext v; field_simp
          rwa [heq] at h''
        rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, mul_zero]
  have hmulc : ∀ (h : ℝ → ℝ) (c : ℝ) (t : ℝ), deriv (fun u => h u * c) t = deriv h t * c := by
    intro h c t
    simpa [mul_comm] using hcmul c h t
  intro f g x y
  have hiter : ∀ n : ℕ,
      (OMA.S_mo_209793.mixed^[n]) (fun u v => f u * g v) =
        fun u v => iteratedDeriv n f u * iteratedDeriv n g v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext u v
      unfold OMA.S_mo_209793.mixed
      simp only [hcmul, hmulc, iteratedDeriv_succ]
  refine ⟨fun n => by rw [hiter n], ?_⟩
  intro z hz
  have hz' : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / n.factorial *
      (iteratedDeriv n f x * iteratedDeriv n g y)) z := by
    convert hz using 1
    funext n
    rw [hiter n]
  have hshift := (hasSum_nat_add_iff' 1).mpr hz'
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, iteratedDeriv_zero] at hshift
  have hterm (n : ℕ) :
      (-1 : ℝ) ^ (n + 1) / (n + 1).factorial *
          (iteratedDeriv (n + 1) f x * iteratedDeriv (n + 1) g y) =
        (-1 : ℝ) ^ (n + 1) / (n + 1).factorial *
          iteratedDeriv (n + 1) f x * iteratedDeriv (n + 1) g y := by ring
  simpa only [hterm] using hshift
