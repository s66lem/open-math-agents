import OMAStatements.S_mo_164083
import Mathlib

private lemma lower_le_self {n : ℕ} (F : OMA.S_mo_164083.Rows n) (i t : Fin (n + 1)) :
    OMA.S_mo_164083.lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.2 le_rfl)

private lemma self_le_upper {n : ℕ} (F : OMA.S_mo_164083.Rows n) (i t : Fin (n + 1)) :
    F i t ≤ OMA.S_mo_164083.upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.2 le_rfl)

private lemma upper_antitone {n : ℕ} (F : OMA.S_mo_164083.Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => OMA.S_mo_164083.upper F i t) := by
  intro i j hij
  unfold OMA.S_mo_164083.upper
  apply Finset.sup'_le
  intro k hk
  exact Finset.le_sup' (fun m => F m t) (Finset.mem_Ici.2 (le_trans hij (Finset.mem_Ici.1 hk)))

private lemma lower_antitone {n : ℕ} (F : OMA.S_mo_164083.Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => OMA.S_mo_164083.lower F i t) := by
  intro i j hij
  unfold OMA.S_mo_164083.lower
  apply Finset.le_inf'
  intro k hk
  exact Finset.inf'_le (fun m => F m t) (Finset.mem_Iic.2 (le_trans (Finset.mem_Iic.1 hk) hij))

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  rcases hF with ⟨h01, hmono, hlast⟩
  have hker : OMA.S_mo_164083.IsKernel (OMA.S_mo_164083.project F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i t
      have hu0 : 0 ≤ OMA.S_mo_164083.upper F i t := (h01 i t).1.trans (self_le_upper F i t)
      have hu1 : OMA.S_mo_164083.upper F i t ≤ 1 :=
        Finset.sup'_le _ _ fun j _ => (h01 j t).2
      have hl0 : 0 ≤ OMA.S_mo_164083.lower F i t :=
        Finset.le_inf' _ _ fun j _ => (h01 j t).1
      have hl1 : OMA.S_mo_164083.lower F i t ≤ 1 := (lower_le_self F i t).trans (h01 i t).2
      unfold OMA.S_mo_164083.project
      constructor <;> linarith
    · intro i t₁ t₂ ht
      have hu : OMA.S_mo_164083.upper F i t₁ ≤ OMA.S_mo_164083.upper F i t₂ := by
        apply Finset.sup'_le
        intro j hj
        exact (hmono j ht).trans (Finset.le_sup' (fun m => F m t₂) hj)
      have hl : OMA.S_mo_164083.lower F i t₁ ≤ OMA.S_mo_164083.lower F i t₂ := by
        apply Finset.le_inf'
        intro j hj
        exact (Finset.inf'_le (fun m => F m t₁) hj).trans (hmono j ht)
      unfold OMA.S_mo_164083.project
      linarith
    · intro i
      have hu : OMA.S_mo_164083.upper F i (Fin.last n) = 1 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun j _ => by rw [hlast j]
        · exact (hlast i).symm.le.trans (self_le_upper F i (Fin.last n))
      have hl : OMA.S_mo_164083.lower F i (Fin.last n) = 1 := by
        apply le_antisymm
        · exact (lower_le_self F i (Fin.last n)).trans (hlast i).le
        · exact Finset.le_inf' _ _ fun j _ => by rw [hlast j]
      unfold OMA.S_mo_164083.project
      rw [hu, hl]
      norm_num
  have hsm : OMA.S_mo_164083.StochMonotone (OMA.S_mo_164083.project F) := by
    intro t i j hij
    unfold OMA.S_mo_164083.project
    linarith [upper_antitone F t hij, lower_antitone F t hij]
  have hiff : ∀ ε : ℝ, 0 ≤ ε →
      ((∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔
        OMA.S_mo_164083.Within F (OMA.S_mo_164083.project F) ε) := by
    intro ε _
    constructor
    · intro hdiff i t
      have hu : OMA.S_mo_164083.upper F i t - F i t ≤ 2 * ε := by
        have : OMA.S_mo_164083.upper F i t ≤ F i t + 2 * ε := by
          apply Finset.sup'_le
          intro j hj
          linarith [hdiff i j t (Finset.mem_Ici.1 hj)]
        linarith
      have hl : F i t - OMA.S_mo_164083.lower F i t ≤ 2 * ε := by
        have : F i t - 2 * ε ≤ OMA.S_mo_164083.lower F i t := by
          apply Finset.le_inf'
          intro j hj
          linarith [hdiff j i t (Finset.mem_Iic.1 hj)]
        linarith
      have h1 := lower_le_self F i t
      have h2 := self_le_upper F i t
      unfold OMA.S_mo_164083.project
      rw [abs_le]
      constructor <;> linarith
    · intro hwin i j t hij
      have hi := abs_le.1 (hwin i t)
      have hj := abs_le.1 (hwin j t)
      have hanti := hsm t hij
      linarith
  refine ⟨hker, hsm, fun ε hε => ⟨hiff ε hε, fun G _ hGsm hGwin => ?_⟩⟩
  rw [← hiff ε hε]
  intro i j t hij
  have hi := abs_le.1 (hGwin i t)
  have hj := abs_le.1 (hGwin j t)
  have hanti := hGsm t hij
  linarith
