import OMAStatements.S_mo_412664

open OMA.S_mo_412664

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  classical
  intro n A h
  have hs : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro x hx y hy hxy hsub
    apply h hx hy hxy
    refine ⟨Finset.card_le_card hsub, ?_⟩
    intro k hkx hky
    let a : Fin x.card := ⟨x.card-1-k, by omega⟩
    let b : Fin y.card := ⟨y.card-1-k, by omega⟩
    let f : Fin x.card → Fin y.card := fun i =>
      (y.orderIsoOfFin rfl).symm ⟨x.orderEmbOfFin rfl i, hsub (x.orderEmbOfFin_mem rfl i)⟩
    have hf : StrictMono f := by
      intro i j hij
      exact (y.orderIsoOfFin rfl).symm.strictMono ((x.orderEmbOfFin rfl).strictMono hij)
    have hmap : (Finset.Ici a).image f ⊆ Finset.Ici (f a) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Ici.mpr (hf.monotone (Finset.mem_Ici.mp hi))
    have hc := Finset.card_le_card hmap
    rw [Finset.card_image_of_injective _ hf.injective, Fin.card_Ici, Fin.card_Ici] at hc
    have hab : f a ≤ b := by change (f a).val ≤ b.val; dsimp [a,b] at hc ⊢; omega
    have he : y.orderEmbOfFin rfl (f a) = x.orderEmbOfFin rfl a :=
      congrArg Subtype.val ((y.orderIsoOfFin rfl).apply_symm_apply _)
    exact he ▸ (y.orderEmbOfFin rfl).monotone hab
  simpa using hs.sperner
