import OMAStatements.S_mo_312107

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  classical
  intro n _ parts _
  constructor
  · rintro ⟨p, hp⟩ color i j hnr hmem
    have hvan : ∀ f ∈ OMA.S_mo_312107.withinBlockSpan parts, f p = 0 := by
      intro f hf
      refine Submodule.span_induction (p := fun g _ => g p = 0) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨c, a, b, hab, rfl⟩
        unfold OMA.S_mo_312107.lineDifference
        simp [(hp c a b).mp hab]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro r x _ hx; simp [hx]
    have h0 := hvan _ hmem
    unfold OMA.S_mo_312107.lineDifference at h0
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, sub_eq_zero] at h0
    exact hnr ((hp color i j).mpr h0)
  · intro hnot
    let V : Submodule ℝ (OMA.S_mo_312107.Placement n) :=
      { carrier := {p | ∀ f ∈ OMA.S_mo_312107.withinBlockSpan parts, f p = 0}
        add_mem' := fun {a b} ha hb f hf => by rw [map_add, ha f hf, hb f hf, add_zero]
        zero_mem' := fun f _ => map_zero f
        smul_mem' := fun r {a} ha f hf => by rw [map_smul, ha f hf, smul_zero] }
    have hex_one : ∀ (color : Fin 3) (i j : Fin n), ¬ (parts color).r i j →
        ∃ p ∈ V, OMA.S_mo_312107.lineDifference color i j p ≠ 0 := by
      intro color i j hnr
      have hnm := hnot color i j hnr
      obtain ⟨φ, hne, hker⟩ := Submodule.exists_le_ker_of_notMem hnm
      let p : OMA.S_mo_312107.Placement n := (Module.evalEquiv ℝ (OMA.S_mo_312107.Placement n)).symm φ
      have hp_eval : ∀ f : OMA.S_mo_312107.Placement n →ₗ[ℝ] ℝ, f p = φ f := by
        intro f
        have := LinearEquiv.apply_symm_apply (Module.evalEquiv ℝ (OMA.S_mo_312107.Placement n)) φ
        exact LinearMap.congr_fun this f
      refine ⟨p, fun f hf => (hp_eval f).trans (hker hf), ?_⟩
      rw [hp_eval]
      exact hne
    let bad : Finset (Fin 3 × Fin n × Fin n) :=
      Finset.univ.filter fun t => ¬ (parts t.1).r t.2.1 t.2.2
    have havoid : ∀ S : Finset (Fin 3 × Fin n × Fin n),
        (∀ t ∈ S, ¬ (parts t.1).r t.2.1 t.2.2) →
        ∃ p ∈ V, ∀ t ∈ S, OMA.S_mo_312107.lineDifference t.1 t.2.1 t.2.2 p ≠ 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, V.zero_mem, fun _ h => by simp at h⟩
      | @insert a s _ ih =>
        intro hS
        obtain ⟨p, hpV, hp⟩ := ih (fun t ht => hS t (Finset.mem_insert_of_mem ht))
        obtain ⟨q, hqV, hq⟩ := hex_one a.1 a.2.1 a.2.2 (hS a (Finset.mem_insert_self a s))
        let f_of : Fin 3 × Fin n × Fin n → OMA.S_mo_312107.Placement n →ₗ[ℝ] ℝ :=
          fun t => OMA.S_mo_312107.lineDifference t.1 t.2.1 t.2.2
        let T : Finset ℝ := (insert a s).image fun t => -(f_of t p) / (f_of t q)
        obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset T
        refine ⟨p + r • q, V.add_mem hpV (V.smul_mem r hqV), fun t ht => ?_⟩
        intro hzero
        rw [map_add, map_smul, smul_eq_mul] at hzero
        by_cases hqt : f_of t q = 0
        · rw [hqt, mul_zero, add_zero] at hzero
          simp only [Finset.mem_insert] at ht
          rcases ht with rfl | hts
          · exact hq hqt
          · exact hp t hts hzero
        · apply hr
          refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
          rw [div_eq_iff hqt]
          linarith
    obtain ⟨p, hpV, hp⟩ := havoid bad (fun t ht => (Finset.mem_filter.mp (show
      t ∈ Finset.univ.filter (fun t : Fin 3 × Fin n × Fin n =>
        ¬ (parts t.1).r t.2.1 t.2.2) from ht)).2)
    refine ⟨p, fun color i j => ?_⟩
    constructor
    · intro hr
      have hmem : OMA.S_mo_312107.lineDifference color i j ∈ OMA.S_mo_312107.withinBlockSpan parts :=
        Submodule.subset_span ⟨color, i, j, hr, rfl⟩
      have h0 := hpV _ hmem
      unfold OMA.S_mo_312107.lineDifference at h0
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, sub_eq_zero] at h0
      exact h0
    · intro heq
      by_contra hnr
      have hne := hp (color, i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnr⟩)
      apply hne
      unfold OMA.S_mo_312107.lineDifference
      simp [heq]
