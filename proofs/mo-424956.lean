import OMAStatements.S_mo_424956

open Filter Topology

private def stepCDF (a x : ℝ) : ℝ := if a ≤ x then 1 else 0

private lemma stepCDF_mono (a : ℝ) : Monotone (stepCDF a) := by
  intro x y hxy
  unfold stepCDF
  split_ifs <;> linarith

private lemma stepCDF_rightCont (a x : ℝ) :
    ContinuousWithinAt (stepCDF a) (Set.Ici x) x := by
  by_cases h : a ≤ x
  · have hconst : ContinuousWithinAt (fun _ : ℝ => (1 : ℝ)) (Set.Ici x) x :=
      continuousWithinAt_const
    refine hconst.congr (fun y hy => ?_) (by simp [stepCDF, h])
    simp only [Set.mem_Ici] at hy
    simp [stepCDF, le_trans h hy]
  · push Not at h
    have hcont : ContinuousAt (stepCDF a) x := by
      have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x := continuousAt_const
      refine hconst.congr ?_
      filter_upwards [eventually_lt_nhds h] with y hy
      simp [stepCDF, not_le.2 hy]
    exact hcont.continuousWithinAt

private lemma stepCDF_atBot (a : ℝ) : Tendsto (stepCDF a) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot a] with x hx
  simp [stepCDF, not_le.2 hx]

private lemma stepCDF_atTop (a : ℝ) : Tendsto (stepCDF a) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  simp [stepCDF, hx]

theorem OMA.solution : type_of% @OMA.S_mo_424956.main := by
  intro ε hε hεhalf n l u hlu hall
  have hcover : ∀ m : Fin (n + 1), ∃ k : Fin n, ∀ x : ℝ,
      l k x ≤ stepCDF (m : ℝ) x ∧ stepCDF (m : ℝ) x ≤ u k x :=
    fun m => hall (stepCDF (m : ℝ)) (stepCDF_mono (m : ℝ)) (stepCDF_rightCont (m : ℝ))
      (stepCDF_atBot (m : ℝ)) (stepCDF_atTop (m : ℝ))
  choose g hg using hcover
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hge.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hi := (hg i (i : ℝ)).2
  have hj := (hg j (i : ℝ)).1
  rw [← hge] at hj
  have hfi : stepCDF (i : ℝ) (i : ℝ) = 1 := by simp [stepCDF]
  have hfj : stepCDF (j : ℝ) (i : ℝ) = 0 := by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hlt
    simp [stepCDF, not_le.2 this]
  rw [hfi] at hi
  rw [hfj] at hj
  have hbound := hlu (g i) (i : ℝ)
  have hle : u (g i) (i : ℝ) - l (g i) (i : ℝ) ≤ ε := (le_abs_self _).trans hbound
  linarith
