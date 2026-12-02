import OMAStatements.S_mo_41123

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  classical
  intro α ι _ E ⟨i₀⟩ hcard hinter
  obtain ⟨a, b, hab, hE0⟩ := Finset.card_eq_two.mp (hcard i₀)
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, ha⟩
  · by_cases hb : ∀ i, b ∈ E i
    · exact Or.inl ⟨b, hb⟩
    · push Not at ha hb
      obtain ⟨i₁, hi₁⟩ := ha
      obtain ⟨i₂, hi₂⟩ := hb
      have hb1 : b ∈ E i₁ := by
        obtain ⟨x, hx⟩ := hinter i₁ i₀
        rw [Finset.mem_inter, hE0] at hx
        rcases Finset.mem_insert.mp hx.2 with rfl | hxb
        · exact absurd hx.1 hi₁
        · rw [Finset.mem_singleton.mp hxb] at hx
          exact hx.1
      obtain ⟨u, v, huv, hE1⟩ := Finset.card_eq_two.mp (hcard i₁)
      have ⟨c, hcb, hE1'⟩ : ∃ c : α, c ≠ b ∧ E i₁ = {b, c} := by
        rw [hE1] at hb1
        rcases Finset.mem_insert.mp hb1 with hbu | hbv
        · exact ⟨v, by simpa only [hbu] using huv.symm, by simpa only [hbu] using hE1⟩
        · have hbv' : b = v := Finset.mem_singleton.mp hbv
          refine ⟨u, by simpa only [hbv'] using huv, ?_⟩
          rw [hbv', hE1, Finset.pair_comm]
      have ha2 : a ∈ E i₂ := by
        obtain ⟨x, hx⟩ := hinter i₂ i₀
        rw [Finset.mem_inter, hE0] at hx
        rcases Finset.mem_insert.mp hx.2 with rfl | hxb
        · exact hx.1
        · rw [Finset.mem_singleton.mp hxb] at hx
          exact absurd hx.1 hi₂
      have hc2 : c ∈ E i₂ := by
        obtain ⟨x, hx⟩ := hinter i₂ i₁
        rw [Finset.mem_inter, hE1'] at hx
        rcases Finset.mem_insert.mp hx.2 with rfl | hxc
        · exact absurd hx.1 hi₂
        · rw [Finset.mem_singleton.mp hxc] at hx
          exact hx.1
      have hca : c ≠ a := by
        intro h
        subst h
        apply hi₁
        rw [hE1']
        simp
      have hE2 : E i₂ = {a, c} := by
        have hsub : ({a, c} : Finset α) ⊆ E i₂ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxc
          · exact ha2
          · rw [Finset.mem_singleton.mp hxc]; exact hc2
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard i₂, Finset.card_pair hca.symm])).symm
      refine Or.inr ⟨a, b, c, fun i => ?_⟩
      by_cases hai : a ∈ E i
      · by_cases hbi : b ∈ E i
        · have hsub : ({a, b} : Finset α) ⊆ E i := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact hai
            · rw [Finset.mem_singleton.mp hxb]; exact hbi
          have hEq : E i = {a, b} :=
            (Finset.eq_of_subset_of_card_le hsub
              (by rw [hcard i, Finset.card_pair hab])).symm
          rw [hEq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        · have hci : c ∈ E i := by
            obtain ⟨x, hx⟩ := hinter i i₁
            rw [Finset.mem_inter, hE1'] at hx
            rcases Finset.mem_insert.mp hx.2 with rfl | hxc
            · exact absurd hx.1 hbi
            · rw [Finset.mem_singleton.mp hxc] at hx; exact hx.1
          have hsub : ({a, c} : Finset α) ⊆ E i := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxc
            · exact hai
            · rw [Finset.mem_singleton.mp hxc]; exact hci
          have hEq : E i = {a, c} :=
            (Finset.eq_of_subset_of_card_le hsub
              (by rw [hcard i, Finset.card_pair hca.symm])).symm
          rw [hEq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
      · have hbi : b ∈ E i := by
          obtain ⟨x, hx⟩ := hinter i i₀
          rw [Finset.mem_inter, hE0] at hx
          rcases Finset.mem_insert.mp hx.2 with rfl | hxb
          · exact absurd hx.1 hai
          · rw [Finset.mem_singleton.mp hxb] at hx; exact hx.1
        have hci : c ∈ E i := by
          obtain ⟨x, hx⟩ := hinter i i₂
          rw [Finset.mem_inter, hE2] at hx
          rcases Finset.mem_insert.mp hx.2 with rfl | hxc
          · exact absurd hx.1 hai
          · rw [Finset.mem_singleton.mp hxc] at hx; exact hx.1
        have hsub : ({b, c} : Finset α) ⊆ E i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxc
          · exact hbi
          · rw [Finset.mem_singleton.mp hxc]; exact hci
        have hEq : E i = {b, c} :=
          (Finset.eq_of_subset_of_card_le hsub
            (by rw [hcard i, Finset.card_pair hcb.symm])).symm
        rw [hEq]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
