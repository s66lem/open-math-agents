import OMAStatements.S_mo_392342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro hall
  let T : Set (Fin 1 → ℝ) := {0}
  have hT_bd : Bornology.IsBounded T := Bornology.isBounded_singleton
  have hT_ne : T.Nonempty := Set.singleton_nonempty 0
  let φ : Fin 1 → ℝ → ℝ := fun _ _ => 1
  have hφ : ∀ i : Fin 1, LipschitzWith 1 (φ i) := fun _ => by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp [φ]
  let F : ℝ → ℝ := id
  have hF_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x := fun _ hx => hx
  have hF_mono : MonotoneOn F (Set.Ici 0) := fun _ _ _ _ h => h
  have hF_conv : ConvexOn ℝ (Set.Ici 0) F := convexOn_id (convex_Ici 0)
  have h := hall 1 T hT_bd hT_ne φ hφ F hF_nn hF_mono hF_conv
  have hne : Nonempty T := ⟨⟨0, Set.mem_singleton 0⟩⟩
  have hlhs : ∀ ε : Fin 1 → Bool,
      F ((1 / 2) * ⨆ t : T, |∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * φ i ((t : Fin 1 → ℝ) i)|) =
        1 / 2 := by
    intro ε
    have hone (t : T) :
        |∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * φ i ((t : Fin 1 → ℝ) i)| = 1 := by
      cases hε : ε 0 <;> simp [φ, hε]
    simp_rw [hone, ciSup_const]
    simp [F]
  have hrhs : ∀ ε : Fin 1 → Bool,
      F |⨆ t : T, ∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * (t : Fin 1 → ℝ) i| = 0 := by
    intro ε
    have h0 : ∀ t : T, (∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * (t : Fin 1 → ℝ) i) = 0 := by
      intro t
      have ht : (t : Fin 1 → ℝ) = 0 := t.2
      simp [ht]
    simp_rw [h0, ciSup_const]
    simp [F]
  simp_rw [hlhs, hrhs] at h
  norm_num at h
