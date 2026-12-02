import OMAStatements.S_mo_446259

open OMA.S_mo_446259

private def longestLen {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) : Fin n → ℕ :=
  WellFounded.fix (InvImage.wf (fun v : Fin n => v.val) Nat.lt_wfRel.wf) fun v rec =>
    1 + (Finset.univ.filter (fun u => before p u v)).attach.sup fun u =>
      rec u.1 (Finset.mem_filter.mp u.2).2.1

private lemma longestLen_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    longestLen p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (longestLen p) := by
  unfold longestLen
  rw [WellFounded.fix_eq]
  congr 1
  rw [Finset.sup_attach]

private lemma exists_chain_of_len {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ k : ℕ, ∀ v : Fin n, v.val = k →
      ∃ s : List (Fin n), s.Pairwise (fun a b => before p b a) ∧
        s.length = longestLen p v ∧ (∀ x ∈ s, x = v ∨ before p x v) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv
    rw [longestLen_eq]
    set S := Finset.univ.filter (fun u => before p u v)
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, hu_max⟩ := Finset.exists_mem_eq_sup S hS (longestLen p)
      have huv : before p u v := (Finset.mem_filter.mp huS).2
      have hult : u.val < k := hv ▸ huv.1
      obtain ⟨s, hs_pw, hs_len, hs_mem⟩ := ih u.val hult u rfl
      refine ⟨v :: s, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hs_pw⟩
        intro x hx
        rcases hs_mem x hx with rfl | hxu
        · exact huv
        · exact ⟨hxu.1.trans huv.1, fun q hq => (hxu.2 q hq).trans (huv.2 q hq)⟩
      · simp [hs_len, hu_max, Nat.add_comm]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hs_mem x hx' with rfl | hxu
          · exact Or.inr huv
          · exact Or.inr ⟨hxu.1.trans huv.1, fun q hq => (hxu.2 q hq).trans (huv.2 q hq)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sup_empty]
      refine ⟨[v], by simp, by simp, ?_⟩
      intro x hx
      left
      simpa using hx

private lemma chain_length_le {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ t : List (Fin n), t.Pairwise (fun a b => before p b a) →
      match t with
      | [] => True
      | v :: _ => t.length ≤ longestLen p v := by
  intro t
  induction t with
  | nil => intro _; trivial
  | cons v rest ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    cases rest with
    | nil =>
      dsimp only
      rw [longestLen_eq]
      simp
    | cons u rest' =>
      have hrest_le : (u :: rest').length ≤ longestLen p u := ih hpw.2
      have huv : before p u v := hpw.1 u (List.mem_cons_self)
      have hu_mem : u ∈ Finset.univ.filter (fun w => before p w v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩
      have hle_sup : longestLen p u ≤ (Finset.univ.filter (fun w => before p w v)).sup (longestLen p) :=
        Finset.le_sup (f := longestLen p) hu_mem
      dsimp only
      rw [longestLen_eq]
      simp only [List.length_cons] at hrest_le ⊢
      omega

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨longestLen p, longestLen_eq p, ?_⟩
  by_cases hn : Nonempty (Fin n)
  · have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr hn
    obtain ⟨v, _, hv_max⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (longestLen p)
    obtain ⟨s, hs_pw, hs_len, _⟩ := exists_chain_of_len p v.val v rfl
    refine ⟨s, hs_pw, hs_len.trans hv_max.symm, ?_⟩
    intro t ht
    cases t with
    | nil => simp
    | cons w rest =>
      have h1 : (w :: rest).length ≤ longestLen p w := chain_length_le p (w :: rest) ht
      have h2 : longestLen p w ≤ Finset.univ.sup (longestLen p) :=
        Finset.le_sup (f := longestLen p) (Finset.mem_univ w)
      omega
  · haveI : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    refine ⟨[], by simp, by simp, ?_⟩
    intro t _
    cases t with
    | nil => simp
    | cons w _ => exact (IsEmpty.false w).elim
