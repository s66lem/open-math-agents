import OMAStatements.S_mo_92751

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let V := Fin n → K
  let G := V ≃ₗ[K] V
  have horbit : MulAction.orbit G P = {Q : Submodule K V | Module.finrank K Q = k} := by
    ext Q
    simp only [MulAction.mem_orbit_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨g, rfl⟩
      change Module.finrank K (P.map g.toLinearMap) = k
      rw [← hP]
      exact (g.submoduleMap P).symm.finrank_eq
    · intro hQ
      obtain ⟨P', hP'⟩ := Submodule.exists_isCompl P
      obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl Q
      have hfinP : Module.finrank K P + Module.finrank K P' = Module.finrank K V :=
        Submodule.finrank_add_eq_of_isCompl hP'
      have hfinQ : Module.finrank K Q + Module.finrank K Q' = Module.finrank K V :=
        Submodule.finrank_add_eq_of_isCompl hQ'
      have hPQ' : Module.finrank K P' = Module.finrank K Q' := by
        rw [show Module.finrank K P = k from hP] at hfinP
        rw [show Module.finrank K Q = k from hQ] at hfinQ
        omega
      let e₁ : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q (hP.trans hQ.symm)
      let e₂ : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq P' Q' hPQ'
      let g : G :=
        (Submodule.prodEquivOfIsCompl P P' hP').symm.trans
          ((LinearEquiv.prodCongr e₁ e₂).trans (Submodule.prodEquivOfIsCompl Q Q' hQ'))
      refine ⟨g, ?_⟩
      change P.map g.toLinearMap = Q
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h1 : (Submodule.prodEquivOfIsCompl P P' hP').symm y = (⟨y, hy⟩, 0) := by
          apply (Submodule.prodEquivOfIsCompl P P' hP').injective
          rw [LinearEquiv.apply_symm_apply]
          change y = y + (0 : V)
          exact (add_zero y).symm
        simp only [g, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, Prod.map_apply,
          map_zero, Submodule.coe_zero]
        change (↑(e₁ ⟨y, hy⟩) + (0 : V)) ∈ Q
        simpa only [add_zero] using (e₁ ⟨y, hy⟩).property
      · intro hx
        let y : P := e₁.symm ⟨x, hx⟩
        refine ⟨y.1, y.2, ?_⟩
        have h1 : (Submodule.prodEquivOfIsCompl P P' hP').symm y.1 = (y, 0) := by
          apply (Submodule.prodEquivOfIsCompl P P' hP').injective
          rw [LinearEquiv.apply_symm_apply]
          change y.val = y.val + (0 : V)
          exact (add_zero y.val).symm
        simp only [g, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, Prod.map_apply,
          map_zero]
        change (↑(e₁ y) : V) + 0 = x
        simp [y]
  have heq : {Q : Submodule K V // Module.finrank K Q = k} ≃ MulAction.orbit G P :=
    Equiv.subtypeEquivRight (fun Q => by
      change Module.finrank K Q = k ↔ Q ∈ MulAction.orbit G P
      rw [horbit]; rfl)
  exact ⟨heq.trans (MulAction.orbitEquivQuotientStabilizer G P)⟩
