import OMAStatements.S_oeis_a383922

open OMA.S_oeis_a383922 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383922.main := by
  norm_num [a, A002104, Finset.sum_range_succ, Nat.factorial_succ]
