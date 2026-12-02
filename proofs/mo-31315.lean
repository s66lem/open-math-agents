import OMAStatements.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hne : S.Nonempty
    · rcases hne with ⟨p0, hp0⟩
      have hbdd1 : BddBelow (Prod.fst '' S) := by
        refine ⟨p0.1 - 1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h := hS x hx p0 hp0
        unfold OMA.S_mo_31315.sqDist at h
        nlinarith
      have hbdd2 : BddBelow (Prod.snd '' S) := by
        refine ⟨p0.2 - 1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h := hS x hx p0 hp0
        unfold OMA.S_mo_31315.sqDist at h
        nlinarith
      refine ⟨sInf (Prod.fst '' S), sInf (Prod.snd '' S), fun x hx => ?_⟩
      simp only [OMA.S_mo_31315.box, Set.mem_setOf_eq]
      refine ⟨csInf_le hbdd1 ⟨x, hx, rfl⟩, ?_, csInf_le hbdd2 ⟨x, hx, rfl⟩, ?_⟩
      · have hle : x.1 - 1 ≤ sInf (Prod.fst '' S) := by
          refine le_csInf ⟨p0.1, p0, hp0, rfl⟩ ?_
          rintro _ ⟨y, hy, rfl⟩
          have h := hS x hx y hy
          unfold OMA.S_mo_31315.sqDist at h
          nlinarith
        linarith
      · have hle : x.2 - 1 ≤ sInf (Prod.snd '' S) := by
          refine le_csInf ⟨p0.2, p0, hp0, rfl⟩ ?_
          rintro _ ⟨y, hy, rfl⟩
          have h := hS x hx y hy
          unfold OMA.S_mo_31315.sqDist at h
          nlinarith
        linarith
    · refine ⟨0, 0, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  · intro a b x hx y hy
    simp only [OMA.S_mo_31315.box, Set.mem_setOf_eq] at hx hy
    unfold OMA.S_mo_31315.sqDist
    nlinarith
