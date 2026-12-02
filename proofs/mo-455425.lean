import OMAStatements.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact ⟨fun a b h => by linarith, fun y => ⟨y - 1, by ring⟩⟩
  · let f : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
    have hmono : StrictMono f :=
      ((Odd.strictMono_pow (by decide : Odd 101)).add
        (Odd.strictMono_pow (by decide : Odd 3))).add_const 17
    refine ⟨hmono.injective, ?_⟩
    intro y
    have hcont : Continuous f := ((continuous_pow 101).add (continuous_pow 3)).add continuous_const
    let M : ℝ := |y| + 20
    have hM1 : 1 ≤ M := by linarith [abs_nonneg y]
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hM3 : M ≤ M ^ 3 := by nlinarith
    have hM101 : 0 ≤ M ^ 101 := by positivity
    have hlo : f (-M) ≤ y := by
      have h1 : (-M) ^ 101 = -(M ^ 101) := Odd.neg_pow (by decide : Odd 101) M
      have h3 : (-M) ^ 3 = -(M ^ 3) := by ring
      dsimp only [f]
      rw [h1, h3]
      linarith [neg_abs_le y]
    have hhi : y ≤ f M := by
      dsimp only [f]
      linarith [le_abs_self y]
    have hiv := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn
    rcases hiv ⟨hlo, hhi⟩ with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
