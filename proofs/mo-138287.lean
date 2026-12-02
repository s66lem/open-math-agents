import OMAStatements.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;>
     simp only [OMA.S_mo_138287.weight, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · contradiction
  · contradiction
  · exact le_max_of_le_right (by linarith)
  · contradiction
  · contradiction
  · exact le_max_of_le_left (by linarith)
  · contradiction
  · contradiction
