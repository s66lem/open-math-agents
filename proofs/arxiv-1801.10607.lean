import OMAStatements.S_arxiv_1801_10607

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_10607.main := by
  intro n k l hn hl hlk
  let zero : Fin n := ⟨0, hn⟩
  let S0 : Finset (Fin (k + 1) → Fin n) := Finset.univ.filter (fun x => x 0 = zero)
  let dir0 : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) => i.val < l)
  have hdir0_card : dir0.card = l := by
    have heq : dir0 = (Finset.univ : Finset (Fin l)).image (Fin.castLE hlk) := by
      ext i
      simp only [dir0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hlk), Finset.card_univ,
      Fintype.card_fin]
  have h0_mem : (0 : Fin (k + 1)) ∈ dir0 := by
    simp [dir0, hl]
  have hcov0 : OMA.S_arxiv_1801_10607.Covers (n := n) (k := k + 1) l S0 (fun _ => dir0) := by
    refine ⟨fun _ _ => hdir0_card, fun y => ?_⟩
    refine ⟨Function.update y 0 zero, ?_, Or.inr ⟨0, h0_mem, y 0, ?_⟩⟩
    · simp [S0]
    · ext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
  have hS0_card : S0.card = n ^ k := by
    have heq : S0 = (Finset.univ : Finset (Fin k → Fin n)).image (Fin.cons zero) := by
      ext x
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨Fin.tail x, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [hx]
        · intro j; rfl
      · rintro ⟨y, rfl⟩
        simp
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      funext i
      have := congrFun hxy i.succ
      simpa using this
  let P : Set ℕ := {m | ∃ S directions,
    OMA.S_arxiv_1801_10607.Covers (n := n) (k := k + 1) l S directions ∧ S.card = m}
  have hPne : P.Nonempty := ⟨n ^ k, S0, fun _ => dir0, hcov0, hS0_card⟩
  refine ⟨sInf P, ⟨Nat.sInf_mem hPne, fun m hm => Nat.sInf_le hm⟩, ?_, Nat.sInf_le ⟨S0, fun _ => dir0, hcov0, hS0_card⟩⟩
  obtain ⟨S, directions, ⟨hdir, hcov⟩, hScard⟩ := Nat.sInf_mem hPne
  let cov : (Fin (k + 1) → Fin n) → Finset (Fin (k + 1) → Fin n) := fun x =>
    insert x ((directions x).biUnion fun i =>
      (Finset.univ.erase (x i)).image fun a => Function.update x i a)
  have hcov_card : ∀ x ∈ S, (cov x).card ≤ l * (n - 1) + 1 := by
    intro x hx
    calc (cov x).card
        ≤ ((directions x).biUnion fun i =>
            (Finset.univ.erase (x i)).image fun a => Function.update x i a).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ i ∈ directions x,
            ((Finset.univ.erase (x i)).image fun a => Function.update x i a).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _i ∈ directions x, (n - 1)) + 1 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
          calc ((Finset.univ.erase (x i)).image fun a => Function.update x i a).card
              ≤ (Finset.univ.erase (x i)).card := Finset.card_image_le
            _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
      _ = l * (n - 1) + 1 := by
          rw [Finset.sum_const, hdir x hx, smul_eq_mul]
  have huniv : (Finset.univ : Finset (Fin (k + 1) → Fin n)) ⊆ S.biUnion cov := by
    intro y _
    rw [Finset.mem_biUnion]
    obtain ⟨x, hx, hy⟩ := hcov y
    refine ⟨x, hx, ?_⟩
    rcases hy with rfl | ⟨i, hi, a, rfl⟩
    · exact Finset.mem_insert_self _ _
    · by_cases ha : a = x i
      · subst ha
        simp [cov]
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩
  have hcard_univ : n ^ (k + 1) = (Finset.univ : Finset (Fin (k + 1) → Fin n)).card := by
    simp
  calc n ^ (k + 1)
      = (Finset.univ : Finset (Fin (k + 1) → Fin n)).card := hcard_univ
    _ ≤ (S.biUnion cov).card := Finset.card_le_card huniv
    _ ≤ ∑ x ∈ S, (cov x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, (l * (n - 1) + 1) := Finset.sum_le_sum hcov_card
    _ = sInf P * (l * (n - 1) + 1) := by rw [Finset.sum_const, smul_eq_mul, hScard]
