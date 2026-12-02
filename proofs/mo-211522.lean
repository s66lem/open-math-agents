import OMAStatements.S_mo_211522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  let Γ : OMA.S_mo_211522.LGraph 1 :=
    { V := Fin 1
      E := Fin 1
      src := fun _ => 0
      tgt := fun _ => 0
      lab := fun _ => 0 }
  let c : List (Γ.E × Bool) := [(0, true)]
  let r : Fin 0 → FreeGroup (Fin 1) := Fin.elim0
  have hc : Γ.IsCycle c :=
    ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.nodup_singleton _,
      List.IsChain.singleton _, rfl⟩
  have hC : ∀ d ∈ ({c} : Set (List (Γ.E × Bool))), Γ.IsCycle d := by
    intro d hd
    rw [Set.mem_singleton_iff.mp hd]
    exact hc
  have hcover : ∀ e : Γ.E, ∃ d ∈ ({c} : Set (List (Γ.E × Bool))), e ∈ d.map Prod.fst := by
    intro e
    exact ⟨c, rfl, by simp [c, show e = 0 from Subsingleton.elim _ _]⟩
  have he := h 1 0 r Γ (fun i => Fin.elim0 i) {c} hC hcover
  have hr : Set.range r = ∅ := by
    ext x
    exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun hx => False.elim hx⟩
  rw [hr, Subgroup.normalClosure_empty] at he
  have hin : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure (Γ.label '' {c}) := by
    apply Subgroup.subset_normalClosure
    exact ⟨c, rfl, by simp [OMA.S_mo_211522.LGraph.label, Γ, c]⟩
  rw [he] at hin
  exact FreeGroup.of_ne_one 0 (Subgroup.mem_bot.mp hin)
