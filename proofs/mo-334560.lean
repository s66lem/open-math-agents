import OMAStatements.S_mo_334560
open OMA.S_mo_334560

private lemma priority_swap {a b : Room} (hab : priority b ≤ priority a) :
    b.p * a.c ≤ a.p * b.c := by
  by_cases ha : a.p + a.c = 0
  · have hap : a.p = 0 := by linarith [a.p_nonneg, a.c_nonneg]
    have hac : a.c = 0 := by linarith [a.p_nonneg, a.c_nonneg]
    rw [hap, hac]; ring_nf; exact le_rfl
  · by_cases hb : b.p + b.c = 0
    · have hbp : b.p = 0 := by linarith [b.p_nonneg, b.c_nonneg]
      have hbc : b.c = 0 := by linarith [b.p_nonneg, b.c_nonneg]
      rw [hbp, hbc]; ring_nf; exact le_rfl
    · have ha_pos : 0 < a.p + a.c := lt_of_le_of_ne (by linarith [a.p_nonneg, a.c_nonneg]) (Ne.symm ha)
      have hb_pos : 0 < b.p + b.c := lt_of_le_of_ne (by linarith [b.p_nonneg, b.c_nonneg]) (Ne.symm hb)
      have hmul : b.p * (a.p + a.c) ≤ a.p * (b.p + b.c) :=
        (div_le_div_iff₀ hb_pos ha_pos).1 hab
      linarith

private lemma utility_swap {a b : Room} (hab : priority b ≤ priority a) (rest : List Room) :
    utility (b :: a :: rest) ≤ utility (a :: b :: rest) := by
  simp only [utility]
  have h := priority_swap hab
  linarith

private lemma utility_cons_mono (r : Room) {xs ys : List Room} (h : utility xs ≤ utility ys) :
    utility (r :: xs) ≤ utility (r :: ys) := by
  simp only [utility]
  have hr : 0 ≤ 1 - r.p := by linarith [r.p_le_one]
  nlinarith

private lemma utility_bubble (x : Room) :
    ∀ (u v : List Room), (∀ y ∈ u, priority y ≤ priority x) →
      utility (u ++ x :: v) ≤ utility (x :: (u ++ v))
  | [], _, _ => by simp
  | y :: u', v, hy => by
    have hih : utility (u' ++ x :: v) ≤ utility (x :: (u' ++ v)) :=
      utility_bubble x u' v (fun z hz => hy z (List.mem_cons_of_mem y hz))
    calc utility ((y :: u') ++ x :: v)
        = utility (y :: (u' ++ x :: v)) := rfl
      _ ≤ utility (y :: x :: (u' ++ v)) := utility_cons_mono y hih
      _ ≤ utility (x :: y :: (u' ++ v)) := utility_swap (hy y (List.mem_cons_self ..)) (u' ++ v)
      _ = utility (x :: ((y :: u') ++ v)) := rfl

private lemma utility_le_of_perm_pairwise :
    ∀ (l other : List Room), l.Perm other →
      l.Pairwise (fun a b => priority b ≤ priority a) →
      utility other ≤ utility l
  | [], other, hperm, _ => by
    have hnil : other = [] := hperm.nil_eq.symm
    rw [hnil]
  | x :: xs, other, hperm, hpw => by
    have hx_mem : x ∈ other := hperm.subset (List.mem_cons_self ..)
    rcases List.mem_iff_append.1 hx_mem with ⟨u, v, rfl⟩
    have hperm_mid : (x :: xs).Perm (x :: (u ++ v)) :=
      hperm.trans List.perm_middle
    have hxs_perm : xs.Perm (u ++ v) := hperm_mid.cons_inv
    rcases List.pairwise_cons.1 hpw with ⟨hforall, hxs_pw⟩
    have hu_le : ∀ y ∈ u, priority y ≤ priority x := fun y hy =>
      hforall y (hxs_perm.symm.subset (List.mem_append_left v hy))
    calc utility (u ++ x :: v)
        ≤ utility (x :: (u ++ v)) := utility_bubble x u v hu_le
      _ ≤ utility (x :: xs) :=
          utility_cons_mono x (utility_le_of_perm_pairwise xs (u ++ v) hxs_perm hxs_pw)

private lemma exists_sublist_best :
    ∀ (L : List Room) (n : ℕ),
      ∃ plan : List Room, plan.Sublist L ∧ plan.length ≤ n ∧ utility plan = best L n
  | [], n => ⟨[], List.Sublist.slnil, by simp, by simp [utility, best]⟩
  | _ :: _, 0 => ⟨[], List.nil_sublist _, by simp, by simp [utility, best]⟩
  | r :: next, k + 1 => by
    obtain ⟨p1, hp1_sub, hp1_len, hp1_u⟩ := exists_sublist_best next (k + 1)
    obtain ⟨p2, hp2_sub, hp2_len, hp2_u⟩ := exists_sublist_best next k
    simp only [best]
    by_cases hle : best next (k + 1) ≤ r.p - r.c + (1 - r.p) * best next k
    · rw [max_eq_right hle]
      refine ⟨r :: p2, List.Sublist.cons₂ r hp2_sub, ?_, ?_⟩
      · simp; omega
      · simp [utility, hp2_u]
    · rw [max_eq_left (le_of_not_ge hle)]
      exact ⟨p1, List.Sublist.cons r hp1_sub, hp1_len, hp1_u⟩

private lemma utility_le_best_of_sublist :
    ∀ (L : List Room) (n : ℕ) (l : List Room),
      l.Sublist L → l.length ≤ n → utility l ≤ best L n
  | [], _, l, hsub, _ => by
    have hnil : l = [] := List.sublist_nil.1 hsub
    rw [hnil]; simp [utility, best]
  | _ :: _, 0, l, _, hlen => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rw [hnil]; simp [utility, best]
  | r :: next, k + 1, l, hsub, hlen => by
    simp only [best]
    cases hsub with
    | cons _ hsub' =>
      exact le_trans (utility_le_best_of_sublist next (k + 1) l hsub' hlen) (le_max_left _ _)
    | cons_cons _ hsub' =>
      rename_i l'
      have hlen' : l'.length ≤ k := by simp at hlen; omega
      have hih := utility_le_best_of_sublist next k l' hsub' hlen'
      have hr : 0 ≤ 1 - r.p := by linarith [r.p_le_one]
      have hstep : utility (r :: l') ≤ r.p - r.c + (1 - r.p) * best next k := by
        simp only [utility]
        nlinarith
      exact le_trans hstep (le_max_right _ _)

private lemma ordered_pairwise (rooms : List Room) :
    (ordered rooms).Pairwise (fun x y => priority y ≤ priority x) := by
  have h := List.pairwise_mergeSort
    (le := fun x y : Room => decide (priority y ≤ priority x))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab)
    (fun a b => by
      rcases le_total (priority b) (priority a) with hab | hba
      · simp [hab]
      · simp [hba])
    rooms
  exact h.imp fun {a b} hab => of_decide_eq_true hab

theorem OMA.solution : type_of% @OMA.S_mo_334560.main := by
  intro rooms n
  have hperm_ord : (ordered rooms).Perm rooms := List.mergeSort_perm rooms _
  obtain ⟨plan, hplan_sub, hplan_len, hplan_u⟩ := exists_sublist_best (ordered rooms) n
  refine ⟨plan, ?_, hplan_len, hplan_u, ?_⟩
  · exact hplan_sub.subperm.trans hperm_ord.subperm
  · intro other hother_sub hother_len
    have hother_ord : other.Subperm (ordered rooms) :=
      hother_sub.trans hperm_ord.symm.subperm
    rcases hother_ord with ⟨l, hl_perm, hl_sub⟩
    have hl_pw : l.Pairwise (fun x y => priority y ≤ priority x) :=
      (ordered_pairwise rooms).sublist hl_sub
    have hl_len : l.length ≤ n := by rw [hl_perm.length_eq]; exact hother_len
    calc utility other
        ≤ utility l := utility_le_of_perm_pairwise l other hl_perm hl_pw
      _ ≤ best (ordered rooms) n := utility_le_best_of_sublist (ordered rooms) n l hl_sub hl_len
      _ = utility plan := hplan_u.symm
