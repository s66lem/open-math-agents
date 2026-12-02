import OMAStatements.S_mo_99685

theorem OMA.solution : type_of% @OMA.S_mo_99685.main := by
  intro X _
  constructor
  · intro hconn e he
    have h01 : ∀ x : X, e x = 0 ∨ e x = 1 := by
      intro x
      have hx : e x * e x = e x := congrFun (congrArg DFunLike.coe he) x
      have hfac : e x * (e x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    let U : Set X := e ⁻¹' Set.Iio (1 / 2)
    let V : Set X := e ⁻¹' Set.Ioi (1 / 2)
    have hU : IsOpen U := isOpen_Iio.preimage e.continuous
    have hV : IsOpen V := isOpen_Ioi.preimage e.continuous
    have hsub : Set.univ ⊆ U ∪ V := by
      intro x _
      rcases h01 x with h0 | h1
      · left; change e x < 1 / 2; linarith
      · right; change 1 / 2 < e x; linarith
    by_cases hUne : (Set.univ ∩ U).Nonempty
    · left
      ext x
      rcases h01 x with h0 | h1
      · exact h0
      · exfalso
        have hVne : (Set.univ ∩ V).Nonempty := ⟨x, trivial, by change 1 / 2 < e x; linarith⟩
        obtain ⟨y, _, hyU, hyV⟩ := hconn.isPreconnected_univ U V hU hV hsub hUne hVne
        change e y < 1 / 2 at hyU
        change 1 / 2 < e y at hyV
        linarith
    · right
      ext x
      rcases h01 x with h0 | h1
      · exfalso
        exact hUne ⟨x, trivial, by change e x < 1 / 2; linarith⟩
      · exact h1
  · intro hidem
    refine ⟨fun U V hU hV hsub ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ => ?_⟩
    by_contra hdisj
    have hUV : ∀ z, z ∈ U → z ∈ V → False := fun z hzU hzV => hdisj ⟨z, trivial, hzU, hzV⟩
    have hUc : Uᶜ = V := by
      ext z
      constructor
      · intro hz
        rcases hsub (Set.mem_univ z) with hzU | hzV
        · exact (hz hzU).elim
        · exact hzV
      · intro hzV hzU
        exact hUV z hzU hzV
    classical
    have hcont : Continuous (fun z : X => if z ∈ U then (1 : ℝ) else 0) := by
      rw [continuous_def]
      intro s _
      by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
      · convert isOpen_univ
        ext z; by_cases hz : z ∈ U <;> simp [hz, h1, h0]
      · convert hU
        ext z; by_cases hz : z ∈ U <;> simp [hz, h1, h0]
      · have hUcOpen : IsOpen Uᶜ := hUc.symm ▸ hV
        convert hUcOpen using 1
        ext z
        by_cases hz : z ∈ U <;> simp [hz, h1, h0]
      · convert isOpen_empty
        ext z; by_cases hz : z ∈ U <;> simp [hz, h1, h0]
    let e : C(X, ℝ) := ⟨fun z => if z ∈ U then 1 else 0, hcont⟩
    have he : e * e = e := by
      ext z
      change (if z ∈ U then (1 : ℝ) else 0) * (if z ∈ U then 1 else 0) =
        if z ∈ U then 1 else 0
      by_cases hz : z ∈ U <;> simp [hz]
    rcases hidem e he with h0 | h1
    · have hx0 : e x = 0 := congrFun (congrArg DFunLike.coe h0) x
      change (if x ∈ U then (1 : ℝ) else 0) = 0 at hx0
      simp [hxU] at hx0
    · have hy1 : e y = 1 := congrFun (congrArg DFunLike.coe h1) y
      have hyU : y ∉ U := fun h => hUV y h hyV
      change (if y ∈ U then (1 : ℝ) else 0) = 1 at hy1
      simp [hyU] at hy1
