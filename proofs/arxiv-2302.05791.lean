import OMAStatements.S_arxiv_2302_05791

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 hm1 hm2 hm3 hm4 hm5 h135 h24 h25
  have hm45 : 0 < m4 - m5 := by linarith
  have h45_ne : m4 - m5 ≠ 0 := hm45.ne'
  have hsolve : ∀ θ1 θ4 θ2 θ3 θ5 : ℝ,
      OMA.S_arxiv_2302_05791.LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 ↔
        let u := (θ4 - m4 * θ1) / (m4 - m5)
        θ2 = θ1 + m1 * u ∧ θ3 = θ4 - m3 * u ∧ θ5 = -m5 * u := by
    intro θ1 θ4 θ2 θ3 θ5
    dsimp only
    unfold OMA.S_arxiv_2302_05791.LinSys
    have hm1' : m1 ≠ 0 := hm1.ne'
    have hm2' : m2 ≠ 0 := hm2.ne'
    have hm3' : m3 ≠ 0 := hm3.ne'
    have hm4' : m4 ≠ 0 := hm4.ne'
    have hm5' : m5 ≠ 0 := hm5.ne'
    constructor
    · rintro ⟨e1, e2, e3⟩
      have h1 : m1 * (θ4 - θ3) = m3 * (θ2 - θ1) := by
        field_simp at e1; linarith
      have h2 : -(m3 * θ5) = m5 * (θ4 - θ3) := by
        field_simp at e2; linarith
      have h3 : m4 * (θ3 - θ2) = m2 * (θ5 - θ4) := by
        field_simp at e3; linarith
      have hu : (θ4 - θ3) / m3 = (θ4 - m4 * θ1) / (m4 - m5) := by
        rw [div_eq_div_iff hm3' h45_ne]
        linear_combination -m3 * h3 + m4 * h1 + m2 * h2 +
          (m3 * θ4 + m5 * (θ4 - θ3)) * h24 - m4 * (θ4 - θ3) * h135
      refine ⟨?_, ?_, ?_⟩
      · rw [← hu]; field_simp; linarith
      · rw [← hu]; field_simp; linarith
      · rw [← hu]; field_simp; linarith
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · field_simp; ring
      · field_simp; ring
      · have hm1eq : m1 = 1 - m3 - m5 := by linarith
        have hm2eq : m2 = 1 - m4 := by linarith
        field_simp [hm2', hm4', h45_ne]
        rw [hm1eq, hm2eq]
        ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ1 θ4
    let u := (θ4 - m4 * θ1) / (m4 - m5)
    refine ⟨(θ1 + m1 * u, θ4 - m3 * u, -m5 * u), (hsolve θ1 θ4 _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨θ2, θ3, θ5⟩ hlin
    obtain ⟨h2, h3, h5⟩ := (hsolve θ1 θ4 θ2 θ3 θ5).mp hlin
    simp [h2, h3, h5, u]
  · have hlb_lt : m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) < m4 := by
      have hnum : 0 < (1 / m5) * m4 - 1 := by
        rw [one_div, sub_pos, inv_mul_eq_div, one_lt_div hm5]
        linarith
      have hden : 0 < m1 * (1 / m5) := by positivity
      linarith [div_pos hnum hden]
    let c := m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5))
    let r := (max 0 c + m4) / 2
    have hr_pos : 0 < r := by
      have hmax : 0 ≤ max 0 c := le_max_left 0 c
      dsimp [r]; linarith
    have hr_gt : c < r := by
      have hmax : c ≤ max 0 c := le_max_right 0 c
      have hmax_lt : max 0 c < m4 := max_lt hm4 hlb_lt
      dsimp [r]; linarith
    have hr_lt : r < m4 := by
      have hmax_lt : max 0 c < m4 := max_lt hm4 hlb_lt
      dsimp [r]; linarith
    refine ⟨(-1, -r), ?_⟩
    unfold OMA.S_arxiv_2302_05791.ThetaL
    refine ⟨by norm_num, by linarith, ?_, ?_⟩
    · simp only [neg_div_neg_eq, div_one]; exact hr_gt
    · simp only [neg_div_neg_eq, div_one]; exact hr_lt
  · unfold OMA.S_arxiv_2302_05791.ThetaL
    let c := m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5))
    have hset : {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ c < p.2 / p.1 ∧ p.2 / p.1 < m4} =
        {p : ℝ × ℝ | p.1 < 0} ∩ {p : ℝ × ℝ | p.2 < 0} ∩
        {p : ℝ × ℝ | p.2 < c * p.1} ∩ {p : ℝ × ℝ | m4 * p.1 < p.2} := by
      ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hx, hy, h1, h2⟩
        refine ⟨⟨⟨hx, hy⟩, ?_⟩, ?_⟩
        · have := (lt_div_iff_of_neg hx).mp h1; linarith
        · have := (div_lt_iff_of_neg hx).mp h2; linarith
      · rintro ⟨⟨⟨hx, hy⟩, h1⟩, h2⟩
        refine ⟨hx, hy, ?_, ?_⟩
        · exact (lt_div_iff_of_neg hx).mpr h1
        · exact (div_lt_iff_of_neg hx).mpr h2
    rw [hset]
    exact (((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst))).inter
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)
  · intro θ1 θ4 θ2 θ3 θ5 hmem hlin
    obtain ⟨hθ1, hθ4, hlow, hhigh⟩ := hmem
    obtain ⟨h2, h3, h5⟩ := (hsolve θ1 θ4 θ2 θ3 θ5).mp hlin
    have hnum_pos : 0 < θ4 - m4 * θ1 := by
      have := (div_lt_iff_of_neg hθ1).mp hhigh
      linarith
    have hu_pos : 0 < (θ4 - m4 * θ1) / (m4 - m5) := div_pos hnum_pos hm45
    refine ⟨?_, by nlinarith, by nlinarith⟩
    rw [h2]
    have hlb : m4 - (m4 - m5) / m1 = m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) := by
      have hm1' : m1 ≠ 0 := hm1.ne'
      have hm5' : m5 ≠ 0 := hm5.ne'
      field_simp
    rw [← hlb] at hlow
    have hlt := (lt_div_iff_of_neg hθ1).mp hlow
    have hlt' : m1 * (θ4 - m4 * θ1) < -(m4 - m5) * θ1 := by
      have hm1' : m1 ≠ 0 := hm1.ne'
      have hmul := mul_lt_mul_of_pos_left hlt hm1
      have : m1 * ((m4 - (m4 - m5) / m1) * θ1) = (m1 * m4 - (m4 - m5)) * θ1 := by
        field_simp
      linarith
    have hdiv : m1 * ((θ4 - m4 * θ1) / (m4 - m5)) < -θ1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hm45]
      linarith
    linarith
