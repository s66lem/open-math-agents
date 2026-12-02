import OMAStatements.S_mo_92517

open OMA.S_mo_92517

theorem OMA.solution : type_of% @OMA.S_mo_92517.main := by
  intro V H
  let X := V ⊕ ({e : V × V // H.Adj e.1 e.2} × ℕ)
  let tails : V → ℕ → Set X := fun v n =>
    {x | match x with
      | .inl w => w = v
      | .inr (e, k) => (e.val.1 = v ∨ e.val.2 = v) ∧ n ≤ k}
  let t : TopologicalSpace X :=
    { IsOpen := fun U => ∀ v : V, Sum.inl v ∈ U → ∃ n, tails v n ⊆ U
      isOpen_univ := fun _ _ => ⟨0, Set.subset_univ _⟩
      isOpen_inter := by
        intro U W hU hW v hv
        obtain ⟨n, hn⟩ := hU v hv.1
        obtain ⟨m, hm⟩ := hW v hv.2
        refine ⟨max n m, ?_⟩
        rintro (w | ⟨e, k⟩) hx
        · exact ⟨hn hx, hm hx⟩
        · exact ⟨hn ⟨hx.1, (le_max_left _ _).trans hx.2⟩,
            hm ⟨hx.1, (le_max_right _ _).trans hx.2⟩⟩
      isOpen_sUnion := by
        intro S hS v hv
        obtain ⟨U, hU, huv⟩ := Set.mem_sUnion.mp hv
        obtain ⟨n, hn⟩ := hS U hU v huv
        exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hU)⟩ }
  letI := t
  have ht (v : V) (n : ℕ) : IsOpen (tails v n) := by
    intro w hw
    change w = v at hw
    subst w
    exact ⟨n, Set.Subset.rfl⟩
  refine ⟨X, t, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    change (Sum.inl u ≠ (Sum.inl v : X) ∧
      ¬ SeparatedNhds ({Sum.inl u} : Set X) {Sum.inl v}) ↔ H.Adj u v
    constructor
    · rintro ⟨hne, hsep⟩
      by_contra hadj
      apply hsep
      refine ⟨tails u 0, tails v 0, ht u 0, ht v 0,
        Set.singleton_subset_iff.mpr rfl, Set.singleton_subset_iff.mpr rfl,
        Set.disjoint_left.mpr ?_⟩
      rintro (w | ⟨e, k⟩) hu hv
      · exact hne (congrArg Sum.inl (hu.symm.trans hv))
      · rcases hu.1 with hu | hu <;> rcases hv.1 with hv | hv
        · exact hne (congrArg Sum.inl (hu.symm.trans hv))
        · exact hadj ((hu ▸ hv ▸ e.property) : H.Adj u v)
        · exact hadj ((hv ▸ hu ▸ e.property.symm) : H.Adj u v)
        · exact hne (congrArg Sum.inl (hu.symm.trans hv))
    · intro hadj
      refine ⟨fun he => hadj.ne (Sum.inl_injective he), ?_⟩
      rintro ⟨U, W, hU, hW, hu, hv, hd⟩
      obtain ⟨n, hn⟩ := hU u (hu (Set.mem_singleton _))
      obtain ⟨m, hm⟩ := hW v (hv (Set.mem_singleton _))
      let x : X := Sum.inr (⟨(u, v), hadj⟩, max n m)
      have hdis := Set.disjoint_left.mp hd
      exact hdis (a := x)
        (hn (a := x) ⟨Or.inl rfl, le_max_left _ _⟩)
        (hm (a := x) ⟨Or.inr rfl, le_max_right _ _⟩)
  · rintro (v | ⟨e, n⟩) hx y hadj
    · exact hx ⟨v, rfl⟩
    · let x : X := Sum.inr (e, n)
      have hs : IsOpen ({x} : Set X) := by
        intro v hv
        simp [x] at hv
      apply hadj.2
      cases y with
      | inl v =>
          refine ⟨{x}, tails v (n + 1), hs, ht v (n + 1),
            Set.Subset.rfl, Set.singleton_subset_iff.mpr rfl, ?_⟩
          apply Set.disjoint_left.mpr
          intro z hz hz'
          have he : z = x := Set.mem_singleton_iff.mp hz
          subst z
          exact Nat.not_succ_le_self n hz'.2
      | inr y =>
          have hs' : IsOpen ({Sum.inr y} : Set X) := by
            intro v hv
            simp at hv
          exact ⟨{x}, {Sum.inr y}, hs, hs', Set.Subset.rfl, Set.Subset.rfl,
            Set.disjoint_singleton.mpr hadj.1⟩
