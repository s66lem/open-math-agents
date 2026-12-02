import OMAStatements.S_mo_380336
import Mathlib.Tactic

open OMA.S_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) ?_⟩, ?_, ?_⟩
  · rintro (i | i) (j | j) h <;> simp_all [completeBipartiteGraph]
  · rintro (i | i) <;> fin_cases i <;> decide
  · rintro ⟨c, hc, ha⟩
    have hmem (i : Fin 3) := And.intro (hc (.inl i)) (hc (.inr i))
    have hne (i j : Fin 3) : c (.inl i) ≠ c (.inr j) := ha _ _ (by simp [completeBipartiteGraph])
    have h₀ := hmem 0
    have h₁ := hmem 1
    have h₂ := hmem 2
    simp [L, Finset.mem_insert, Finset.mem_singleton] at h₀ h₁ h₂
    have := hne 0 0
    have := hne 0 1
    have := hne 0 2
    have := hne 1 0
    have := hne 1 1
    have := hne 1 2
    have := hne 2 0
    have := hne 2 1
    have := hne 2 2
    omega
