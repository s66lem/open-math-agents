import OMAStatements.S_mo_84076

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  intro n
  let e : (Fin n → Bool) → (Fin n → ℝ) := fun b i => if b i then 1 else 0
  have he : Function.Injective e := by
    intro b₁ b₂ h
    funext i
    have hi := congr_fun h i
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all [e]
  have hset : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} = Set.range e := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_range, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
      Finset.mem_univ, true_implies]
    constructor
    · intro hx
      refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
      have hi : x i = 0 ∨ x i = 1 := by
        have hsq : x i ^ 2 - x i = 0 := sq_eq_zero_iff.mp (hx i)
        have hfac : x i * (x i - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hi with h0 | h1 <;> simp [e, h0, h1]
    · rintro ⟨b, rfl⟩ i
      cases b i <;> simp [e]
  rw [hset, Set.ncard_range_of_injective he, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
