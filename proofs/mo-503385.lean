import OMAStatements.S_mo_503385

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hw hn
  have hr := (RCLike.continuous_re.tendsto (innerSL 𝕜 l l)).comp (hw (innerSL 𝕜 l))
  have ht : Filter.Tendsto
      (fun n => ‖l‖ ^ 2 - 2 * RCLike.re (innerSL 𝕜 l (x n)) + ‖x n‖ ^ 2)
      Filter.atTop (nhds (‖l‖ ^ 2 - 2 * RCLike.re (innerSL 𝕜 l l) + ‖l‖ ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hr)).add (hn.pow 2)
  have hzero : ‖l‖ ^ 2 - 2 * RCLike.re (innerSL 𝕜 l l) + ‖l‖ ^ 2 = 0 := by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq]
    ring
  rw [hzero] at ht
  have hsq (n : ℕ) : ‖x n - l‖ ^ 2 =
      ‖l‖ ^ 2 - 2 * RCLike.re (innerSL 𝕜 l (x n)) + ‖x n‖ ^ 2 := by
    rw [norm_sub_rev, @norm_sub_sq 𝕜, innerSL_apply_apply]
  rw [← show (fun n => ‖x n - l‖ ^ 2) = _ from funext hsq] at ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => by simp [Real.sqrt_sq (norm_nonneg _)]
