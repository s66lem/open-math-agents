import OMAStatements.S_mo_81919

private lemma grid_adj_iff (u v : ℤ × ℤ) :
    OMA.S_mo_81919.grid.Adj u v ↔ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := by
  unfold OMA.S_mo_81919.grid
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have h1 : (u.1 - v.1).natAbs = (v.1 - u.1).natAbs := by
        rw [← Int.natAbs_neg, neg_sub]
      have h2 : (u.2 - v.2).natAbs = (v.2 - u.2).natAbs := by
        rw [← Int.natAbs_neg, neg_sub]
      rw [h1, h2]
      exact h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

private lemma walk_length_ge (u v : ℤ × ℤ) (p : OMA.S_mo_81919.grid.Walk u v) :
    (u.1 - v.1).natAbs + (u.2 - v.2).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    rw [grid_adj_iff] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    have h1 : (a.1 - c.1).natAbs ≤ (a.1 - b.1).natAbs + (b.1 - c.1).natAbs := by
      have : a.1 - c.1 = (a.1 - b.1) + (b.1 - c.1) := by ring
      rw [this]
      exact Int.natAbs_add_le _ _
    have h2 : (a.2 - c.2).natAbs ≤ (a.2 - b.2).natAbs + (b.2 - c.2).natAbs := by
      have : a.2 - c.2 = (a.2 - b.2) + (b.2 - c.2) := by ring
      rw [this]
      exact Int.natAbs_add_le _ _
    omega

private lemma exists_walk_x (y : ℤ) (a b : ℤ) :
    ∃ p : OMA.S_mo_81919.grid.Walk (a, y) (b, y), p.length = (a - b).natAbs := by
  induction hn : (a - b).natAbs generalizing a with
  | zero =>
    have hab : a = b := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn)
    subst hab
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    by_cases hlt : a < b
    · have hstep : ((a + 1) - b).natAbs = k := by omega
      obtain ⟨p, hp⟩ := ih (a + 1) hstep
      have hadj : OMA.S_mo_81919.grid.Adj (a, y) (a + 1, y) := by
        rw [grid_adj_iff]; omega
      exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩
    · have hgt : b < a := by omega
      have hstep : ((a - 1) - b).natAbs = k := by omega
      obtain ⟨p, hp⟩ := ih (a - 1) hstep
      have hadj : OMA.S_mo_81919.grid.Adj (a, y) (a - 1, y) := by
        rw [grid_adj_iff]; omega
      exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

private lemma exists_walk_y (x : ℤ) (a b : ℤ) :
    ∃ p : OMA.S_mo_81919.grid.Walk (x, a) (x, b), p.length = (a - b).natAbs := by
  induction hn : (a - b).natAbs generalizing a with
  | zero =>
    have hab : a = b := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn)
    subst hab
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    by_cases hlt : a < b
    · have hstep : ((a + 1) - b).natAbs = k := by omega
      obtain ⟨p, hp⟩ := ih (a + 1) hstep
      have hadj : OMA.S_mo_81919.grid.Adj (x, a) (x, a + 1) := by
        rw [grid_adj_iff]; omega
      exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩
    · have hgt : b < a := by omega
      have hstep : ((a - 1) - b).natAbs = k := by omega
      obtain ⟨p, hp⟩ := ih (a - 1) hstep
      have hadj : OMA.S_mo_81919.grid.Adj (x, a) (x, a - 1) := by
        rw [grid_adj_iff]; omega
      exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

private lemma grid_dist_eq (u v : ℤ × ℤ) :
    OMA.S_mo_81919.grid.dist u v = (u.1 - v.1).natAbs + (u.2 - v.2).natAbs := by
  obtain ⟨px, hpx⟩ := exists_walk_x u.2 u.1 v.1
  obtain ⟨py, hpy⟩ := exists_walk_y v.1 u.2 v.2
  let p := px.append py
  have hle : OMA.S_mo_81919.grid.dist u v ≤ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs := by
    calc
      OMA.S_mo_81919.grid.dist u v ≤ p.length := SimpleGraph.dist_le p
      _ = (u.1 - v.1).natAbs + (u.2 - v.2).natAbs := by simp [p, hpx, hpy]
  have hreach : OMA.S_mo_81919.grid.Reachable u v := ⟨p⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge : (u.1 - v.1).natAbs + (u.2 - v.2).natAbs ≤ OMA.S_mo_81919.grid.dist u v := by
    rw [← hq]
    exact walk_length_ge u v q
  omega

theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  constructor
  · refine ⟨fun u v => ?_⟩
    obtain ⟨px, _⟩ := exists_walk_x u.2 u.1 v.1
    obtain ⟨py, _⟩ := exists_walk_y v.1 u.2 v.2
    exact ⟨px.append py⟩
  · intro v n hn
    have hset : {w : ℤ × ℤ | OMA.S_mo_81919.grid.dist v w = n} =
        (fun d : ℤ × ℤ => (v.1 + d.1, v.2 + d.2)) ''
          {d : ℤ × ℤ | d.1.natAbs + d.2.natAbs = n} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_image, grid_dist_eq]
      constructor
      · intro hw
        refine ⟨(w.1 - v.1, w.2 - v.2), ?_, by ext <;> ring⟩
        have h1 : (w.1 - v.1).natAbs = (v.1 - w.1).natAbs := by rw [← Int.natAbs_neg, neg_sub]
        have h2 : (w.2 - v.2).natAbs = (v.2 - w.2).natAbs := by rw [← Int.natAbs_neg, neg_sub]
        rw [h1, h2]; exact hw
      · rintro ⟨d, hd, rfl⟩
        have h1 : (v.1 - (v.1 + d.1)).natAbs = d.1.natAbs := by
          have : v.1 - (v.1 + d.1) = -d.1 := by ring
          rw [this, Int.natAbs_neg]
        have h2 : (v.2 - (v.2 + d.2)).natAbs = d.2.natAbs := by
          have : v.2 - (v.2 + d.2) = -d.2 := by ring
          rw [this, Int.natAbs_neg]
        rw [h1, h2]; exact hd
    rw [hset, Set.ncard_image_of_injective _ (fun a b h => by
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      ext <;> linarith)]
    let φ : Fin 4 × Fin n → ℤ × ℤ := fun ⟨q, k⟩ =>
      match q.val with
      | 0 => ((k.val : ℤ), ((n - k.val : ℕ) : ℤ))
      | 1 => (((n - k.val : ℕ) : ℤ), -((k.val : ℤ)))
      | 2 => (-((k.val : ℤ)), -(((n - k.val : ℕ) : ℤ)))
      | _ => (-(((n - k.val : ℕ) : ℤ)), (k.val : ℤ))
    have hinj : Function.Injective φ := by
      rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
      fin_cases q₁ <;> fin_cases q₂ <;> simp only [φ, Prod.mk.injEq] at h <;>
        first
        | (exfalso; omega)
        | (have : k₁ = k₂ := Fin.ext (by omega); subst this; rfl)
    have hrange : Set.range φ = {d : ℤ × ℤ | d.1.natAbs + d.2.natAbs = n} := by
      ext ⟨x, y⟩
      simp only [Set.mem_range, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨q, k⟩, h⟩
        fin_cases q <;> simp only [φ, Prod.mk.injEq] at h <;>
          (rcases h with ⟨rfl, rfl⟩; omega)
      · intro hxy
        by_cases h0 : 0 ≤ x ∧ 0 < y
        · refine ⟨(0, ⟨x.toNat, by omega⟩), ?_⟩
          simp only [φ, Fin.val_zero, Prod.mk.injEq]
          omega
        · by_cases h1 : 0 < x ∧ y ≤ 0
          · refine ⟨(1, ⟨(-y).toNat, by omega⟩), ?_⟩
            simp only [φ, Fin.val_one, Prod.mk.injEq]
            omega
          · by_cases h2 : x ≤ 0 ∧ y < 0
            · refine ⟨(2, ⟨(-x).toNat, by omega⟩), ?_⟩
              simp only [φ, Fin.val_two, Prod.mk.injEq]
              omega
            · refine ⟨(3, ⟨y.toNat, by omega⟩), ?_⟩
              simp only [φ, Prod.mk.injEq]
              omega
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
