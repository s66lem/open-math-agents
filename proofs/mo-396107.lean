import OMAStatements.S_mo_396107

import Mathlib

open OMA.S_mo_396107

theorem OMA.solution : type_of% @OMA.S_mo_396107.main := by
  have check (q : Fin 3) :
      ∀ v : Fin 7, ∀ m : Fin (v.val + 1), ∀ s r : Fin (m.val + 1),
        r.val + m.val ≤ v.val → Ident (q.val + 2) v.val m.val s.val r.val := by
    fin_cases q <;> decide +kernel
  intro q hq v hv m hm s hs r hr hsum
  have hq' : q = 2 ∨ q = 3 ∨ q = 4 := by simpa using hq
  have hq0 : q - 2 < 3 := by omega
  have hq1 : q - 2 + 2 = q := by omega
  have h := check ⟨q - 2, hq0⟩ ⟨v, Finset.mem_range.mp hv⟩ ⟨m, Finset.mem_range.mp hm⟩
    ⟨s, Finset.mem_range.mp hs⟩ ⟨r, Finset.mem_range.mp hr⟩ hsum
  simpa only [hq1] using h
