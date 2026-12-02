import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hm π
  have huniq (v a b : Fin n) (ha : (M.map π.toEmbedding).Adj v a)
      (hb : (M.map π.toEmbedding).Adj v b) : a = b := by
    have he (x y : Fin n) : (M.map π.toEmbedding).Adj x y ↔ M.Adj (π.symm x) (π.symm y) := by
      simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
        (SimpleGraph.map_adj_apply (G := M) (f := π.toEmbedding) (a := π.symm x) (b := π.symm y))
    obtain ⟨w, _, hw⟩ := hm (π.symm v)
    exact π.symm.injective ((hw _ ((he _ _).mp ha)).trans (hw _ ((he _ _).mp hb)).symm)
  intro v c hc
  have hl := hc.three_le_length
  have h := huniq (c.getVert 1) (c.getVert 0) (c.getVert 2)
    (c.adj_getVert_succ (i := 0) (by omega)).symm (c.adj_getVert_succ (i := 1) (by omega))
  have he := hc.getVert_injOn' (show 0 ≤ c.length-1 by omega)
    (show 2 ≤ c.length-1 by omega) h
  omega
