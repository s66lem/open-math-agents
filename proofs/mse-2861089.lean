import OMAStatements.S_mse_2861089

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have hramsey : ∀ k a b : ℕ, a + b = k → ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour false t) := by
    intro k
    induction k with
    | zero =>
      intro a b hab s hs
      have ha : a = 0 := by omega
      subst ha
      have hne : s.Nonempty := Finset.card_pos.mp (by simpa using hs)
      rcases hne with ⟨v, hv⟩
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
      intro x hx y hy hxy
      simp at hx hy
      exact False.elim (hxy (hx.trans hy.symm))
    | succ k ih =>
      intro a b hab s hs
      cases a with
      | zero =>
        have hne : s.Nonempty := Finset.card_pos.mp (by simpa using hs)
        rcases hne with ⟨v, hv⟩
        left
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
        intro x hx y hy hxy
        simp at hx hy
        exact False.elim (hxy (hx.trans hy.symm))
      | succ a =>
        cases b with
        | zero =>
          have hne : s.Nonempty := Finset.card_pos.mp (by simpa using hs)
          rcases hne with ⟨v, hv⟩
          right
          refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
          intro x hx y hy hxy
          simp at hx hy
          exact False.elim (hxy (hx.trans hy.symm))
        | succ b =>
          have hpos : 0 < s.card := by
            have hcp : 0 < (a + 1 + (b + 1)).choose (a + 1) := Nat.choose_pos (by omega)
            omega
          rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
          let s' := s.erase v
          let sT := s'.filter (fun u => colour v u = true)
          let sF := s'.filter (fun u => colour v u = false)
          have hsplit : sT.card + sF.card = s'.card := by
            have hdisj : Disjoint sT sF := by
              rw [Finset.disjoint_filter]
              intro u _ h1 h2
              rw [h1] at h2
              exact Bool.noConfusion h2
            have hunion : sT ∪ sF = s' := by
              ext u
              simp only [sT, sF, Finset.mem_union, Finset.mem_filter]
              cases colour v u <;> simp
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hcard' : s'.card + 1 = s.card := by
            have := Finset.card_erase_add_one hv
            exact this
          have hchoose : (a + 1 + (b + 1)).choose (a + 1) =
              (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
            have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
            have h2 : a + (b + 1) = a + b + 1 := by omega
            have h3 : a + 1 + b = a + b + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ]
          by_cases hT : (a + (b + 1)).choose a ≤ sT.card
          · rcases ih a (b + 1) (by omega) sT hT with ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
            · left
              have hv_not : v ∉ t := fun hvt => (Finset.mem_erase.mp (Finset.mem_filter.mp (hts hvt)).1).1 rfl
              refine ⟨insert v t, ?_, ?_, ?_⟩
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hut
                · exact hv
                · exact Finset.erase_subset v s (Finset.filter_subset _ _ (hts hut))
              · rw [Finset.card_insert_of_notMem hv_not]; omega
              · intro x hx y hy hxy
                rcases Finset.mem_insert.mp hx with rfl | hxt <;>
                  rcases Finset.mem_insert.mp hy with rfl | hyt
                · exact False.elim (hxy rfl)
                · exact (Finset.mem_filter.mp (hts hyt)).2
                · rw [hsym]; exact (Finset.mem_filter.mp (hts hxt)).2
                · exact htm x hxt y hyt hxy
            · right
              exact ⟨t, fun u hu => Finset.erase_subset v s (Finset.filter_subset _ _ (hts hu)), htc, htm⟩
          · have hF : (a + 1 + b).choose (a + 1) ≤ sF.card := by omega
            rcases ih (a + 1) b (by omega) sF hF with ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
            · left
              exact ⟨t, fun u hu => Finset.erase_subset v s (Finset.filter_subset _ _ (hts hu)), htc, htm⟩
            · right
              have hv_not : v ∉ t := fun hvt => (Finset.mem_erase.mp (Finset.mem_filter.mp (hts hvt)).1).1 rfl
              refine ⟨insert v t, ?_, ?_, ?_⟩
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hut
                · exact hv
                · exact Finset.erase_subset v s (Finset.filter_subset _ _ (hts hut))
              · rw [Finset.card_insert_of_notMem hv_not]; omega
              · intro x hx y hy hxy
                rcases Finset.mem_insert.mp hx with rfl | hxt <;>
                  rcases Finset.mem_insert.mp hy with rfl | hyt
                · exact False.elim (hxy rfl)
                · exact (Finset.mem_filter.mp (hts hyt)).2
                · rw [hsym]; exact (Finset.mem_filter.mp (hts hxt)).2
                · exact htm x hxt y hyt hxy
  refine ⟨fun a b s hs => hramsey (a + b) a b rfl s hs, ?_⟩
  intro n s hs
  have hle : (n + n).choose n ≤ 4 ^ n := by
    calc (n + n).choose n
        ≤ ∑ k ∈ Finset.range (n + n + 1), (n + n).choose k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (n + n) := Nat.sum_range_choose (n + n)
      _ = 4 ^ n := by rw [show n + n = 2 * n by omega, pow_mul]; norm_num
  rcases hramsey (n + n) n n rfl s (hle.trans hs) with ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
  · exact ⟨true, t, hts, htc, htm⟩
  · exact ⟨false, t, hts, htc, htm⟩
