import OMAStatements.S_arxiv_2501_08735
import Mathlib

open OMA.S_arxiv_2501_08735

private lemma card_other_in_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c : V → Bool)
    (hc : IsRedBlueDColouring G d c) (v : V) (S : Finset V)
    (hadj : ∀ w ∈ S, G.Adj v w) (hdiff : ∀ w ∈ S, c w ≠ c v) :
    S.card ≤ d := by
  have hsub : S ⊆ Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj w hw, hdiff w hw⟩
  exact le_trans (Finset.card_le_card hsub) (hc.2.2 v)

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd hc
  constructor
  · intro r K hr hK v hv w hw
    by_contra hne
    let S1 := K.filter (fun u => c u ≠ c v)
    let S2 := K.filter (fun u => c u ≠ c w)
    have hS1 : S1.card ≤ d := by
      refine card_other_in_subset G d c hc v S1 (fun u hu => ?_) (fun u hu => (Finset.mem_filter.mp hu).2)
      have huK := (Finset.mem_filter.mp hu).1
      have huv : v ≠ u := fun h => (Finset.mem_filter.mp hu).2 (h ▸ rfl)
      exact hK.1 hv huK huv
    have hS2 : S2.card ≤ d := by
      refine card_other_in_subset G d c hc w S2 (fun u hu => ?_) (fun u hu => (Finset.mem_filter.mp hu).2)
      have huK := (Finset.mem_filter.mp hu).1
      have hwu : w ≠ u := fun h => (Finset.mem_filter.mp hu).2 (h ▸ rfl)
      exact hK.1 hw huK hwu
    have hcov : K ⊆ S1 ∪ S2 := by
      intro u hu
      by_cases h1 : c u = c v
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, by rw [h1]; exact hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩)
    have hcard : K.card ≤ S1.card + S2.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
    have hKr : K.card = r := hK.2
    omega
  · intro r s A B _ hA hB hadj hmin hmax
    have hmono : ∀ (X Y : Finset V), 2 * d + 1 ≤ X.card → 2 * d ≤ Y.card →
        (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) → ∀ v ∈ X ∪ Y, ∀ w ∈ X ∪ Y, c v = c w := by
      intro X Y hX hY hXY
      have hYmono : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, c y₁ = c y₂ := by
        intro y₁ hy₁ y₂ hy₂
        by_contra hne
        let S1 := X.filter (fun x => c x ≠ c y₁)
        let S2 := X.filter (fun x => c x ≠ c y₂)
        have hS1 : S1.card ≤ d := card_other_in_subset G d c hc y₁ S1
          (fun x hx => (hXY x (Finset.mem_filter.mp hx).1 y₁ hy₁).symm)
          (fun x hx => (Finset.mem_filter.mp hx).2)
        have hS2 : S2.card ≤ d := card_other_in_subset G d c hc y₂ S2
          (fun x hx => (hXY x (Finset.mem_filter.mp hx).1 y₂ hy₂).symm)
          (fun x hx => (Finset.mem_filter.mp hx).2)
        have hcov : X ⊆ S1 ∪ S2 := by
          intro x hx
          by_cases h1 : c x = c y₁
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by rw [h1]; exact hne⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
        have hcard : X.card ≤ S1.card + S2.card :=
          le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
        omega
      have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
      rcases hYne with ⟨y₀, hy₀⟩
      have hXeq : ∀ x ∈ X, c x = c y₀ := by
        intro x hx
        by_contra hne
        have hle : Y.card ≤ d := card_other_in_subset G d c hc x Y
          (fun y hy => hXY x hx y hy)
          (fun y hy => by rw [hYmono y hy y₀ hy₀]; exact Ne.symm hne)
        omega
      intro v hv w hw
      have hvc : c v = c y₀ := by
        rcases Finset.mem_union.mp hv with hvX | hvY
        · exact hXeq v hvX
        · exact hYmono v hvY y₀ hy₀
      have hwc : c w = c y₀ := by
        rcases Finset.mem_union.mp hw with hwX | hwY
        · exact hXeq w hwX
        · exact hYmono w hwY y₀ hy₀
      rw [hvc, hwc]
    by_cases hle : r ≤ s
    · have h1 := hmono B A (by omega) (by omega) (fun b hb a ha => (hadj a ha b hb).symm)
      intro v hv w hw
      rw [Finset.union_comm] at h1
      exact h1 v hv w hw
    · exact hmono A B (by omega) (by omega) hadj
