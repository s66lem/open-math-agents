import OMAStatements.S_mo_58408

open OMA.S_mo_58408

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | @cons a t ih =>
    intro h
    have ha : Odd a := (h a (Multiset.mem_cons_self a t)).2
    have ht : t.sum % 2 = Multiset.card t % 2 := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    obtain ⟨k, rfl⟩ := ha
    simp only [Multiset.sum_cons, Multiset.card_cons]
    omega
