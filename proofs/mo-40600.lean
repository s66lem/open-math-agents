import OMAStatements.S_mo_40600

open OMA.S_mo_40600

private def posetR (a b : Vertex) : Bool :=
  a == b || a == 0 || b == 1 ||
  (a == 2 && (b == 4 || b == 5 || b == 7 || b == 8 || b == 9)) ||
  (a == 3 && (b == 4 || b == 6 || b == 7 || b == 8 || b == 9)) ||
  (a == 4 && (b == 7 || b == 9)) ||
  (a == 5 && (b == 7 || b == 8)) ||
  (a == 6 && (b == 8 || b == 9))

private def posetRank (a : Vertex) : ℕ :=
  if a == 0 then 0
  else if a == 2 || a == 3 then 1
  else if a == 4 || a == 5 || a == 6 then 2
  else if a == 7 || a == 8 || a == 9 then 3
  else 4

theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨posetR, posetRank, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
