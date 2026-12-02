import OMAStatements.S_arxiv_2407_17965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  have hsub : S ⊆ OMA.S_arxiv_2407_17965.hull S := by
    intro x hx
    exact Set.mem_sInter.mpr fun T hT => hT.1 hx
  constructor
  · rintro ⟨m, hm, huniq⟩
    have hle_all : ∀ x ∈ S, x ≤ m := by
      intro x hx
      obtain ⟨y, hxy, hy⟩ := Set.Finite.exists_le_maximal (Set.toFinite S) hx
      rwa [huniq y hy] at hxy
    have hhull_le : ∀ x ∈ OMA.S_arxiv_2407_17965.hull S, x ≤ m := by
      intro x hx
      have hIic : S ⊆ Set.Iic m ∧ (Set.Iic m).OrdConnected := ⟨hle_all, Set.ordConnected_Iic⟩
      exact Set.mem_sInter.mp hx (Set.Iic m) hIic
    refine ⟨m, ⟨hsub hm.1, fun y hy _ => hhull_le y hy⟩, fun y hy => ?_⟩
    exact le_antisymm (hhull_le y hy.1) (hy.2 (hsub hm.1) (hhull_le y hy.1))
  · rintro ⟨m, hm, huniq⟩
    have hge_all : ∀ x ∈ S, m ≤ x := by
      intro x hx
      obtain ⟨y, hyx, hy⟩ := Set.Finite.exists_le_maximal
        (α := Pᵒᵈ) (Set.toFinite S) hx
      have hy' : Minimal (fun x => x ∈ S) y := hy
      have hyeq := huniq y hy'
      exact hyeq ▸ hyx
    have hhull_ge : ∀ x ∈ OMA.S_arxiv_2407_17965.hull S, m ≤ x := by
      intro x hx
      have hIci : S ⊆ Set.Ici m ∧ (Set.Ici m).OrdConnected := ⟨hge_all, Set.ordConnected_Ici⟩
      exact Set.mem_sInter.mp hx (Set.Ici m) hIci
    refine ⟨m, ⟨hsub hm.1, fun y hy _ => hhull_ge y hy⟩, fun y hy => ?_⟩
    exact le_antisymm (hy.2 (hsub hm.1) (hhull_ge y hy.1)) (hhull_ge y hy.1)
