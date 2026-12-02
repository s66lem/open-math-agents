import OMAStatements.S_mo_272369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  let e : Fin (n + k) ≃ Fin (k + n) := finCongr (Nat.add_comm n k)
  refine Finset.card_bij (fun π _ => Equiv.permCongr e π⁻¹) ?_ ?_ ?_
  · intro π hπ
    simp only [OMA.S_mo_272369.B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro j
    let i : Fin (n + k) := π⁻¹ (e.symm j)
    have hi := hπ i
    have hπi : ((π i : ℕ) : ℤ) = (j.val : ℤ) := by
      simp [i, e]
    have hval : ((Equiv.permCongr e π⁻¹ j : ℕ) : ℤ) = (i.val : ℤ) := by
      simp [i, e]
    rw [hval]
    omega
  · intro π₁ _ π₂ _ h
    have hinv : π₁⁻¹ = π₂⁻¹ := (Equiv.permCongr e).injective h
    exact inv_injective hinv
  · intro σ hσ
    let π : Equiv.Perm (Fin (n + k)) := (Equiv.permCongr e.symm σ)⁻¹
    refine ⟨π, ?_, ?_⟩
    · simp only [OMA.S_mo_272369.B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j
      let i : Fin (k + n) := σ⁻¹ (e j)
      have hi := hσ i
      have hσi : ((σ i : ℕ) : ℤ) = (j.val : ℤ) := by
        simp [i, e]
      have hval : ((π j : ℕ) : ℤ) = (i.val : ℤ) := by
        have he : π j = e.symm i := by
          apply (e.symm.permCongr σ).injective
          change (e.symm.permCongr σ) ((e.symm.permCongr σ)⁻¹ j) =
            (e.symm.permCongr σ) (e.symm i)
          rw [show (e.symm.permCongr σ) ((e.symm.permCongr σ)⁻¹ j) = j from
            (e.symm.permCongr σ).apply_symm_apply j]
          simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
          change j = e.symm (σ (σ⁻¹ (e j)))
          simp
        rw [he]
        rfl
      rw [hval]
      omega
    · simpa only [π, inv_inv, ← Equiv.permCongr_symm] using e.permCongr.apply_symm_apply σ
