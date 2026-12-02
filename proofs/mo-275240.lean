import OMAStatements.S_mo_275240
import Mathlib

private lemma walk_neg_one_prod {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v),
      (p.edges.map (fun _ => (-1 : ℤ))).prod = if c u = c v then 1 else -1
  | _, _, .nil => by simp
  | u, v, .cons (v := w) h p => by
    have hne : c u ≠ c w := c.valid h
    have ih := walk_neg_one_prod c p
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons, ih]
    have h2 : ∀ a b : Fin 2, a ≠ b → ∀ d : Fin 2, (a = d ↔ b ≠ d) := by decide
    by_cases hbd : c w = c v
    · rw [if_pos hbd, if_neg (by intro heq; exact hne (heq.trans hbd.symm))]
      norm_num
    · rw [if_neg hbd, if_pos (h2 (c u) (c w) hne (c v) |>.mpr hbd)]
      norm_num

theorem OMA.solution : type_of% @OMA.S_mo_275240.main := by
  intro V G
  constructor
  · have hone : ∀ l : List (Sym2 V), (l.map (fun _ => (1 : ℤ))).prod = 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact fun _ p => hone p.edges
  · rintro ⟨c⟩ v p
    simpa using walk_neg_one_prod c p
