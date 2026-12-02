import OMAStatements.S_mo_120545

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x ha hc
  have hprod : (a + b * x) * (c + d * x) ≠ 0 := mul_ne_zero ha hc
  have hsum :
      u / (a + b * x) + v / (c + d * x) =
        (u * (c + d * x) + v * (a + b * x)) / ((a + b * x) * (c + d * x)) := by
    rw [div_add_div _ _ ha hc]
    ring
  rw [hsum]
  constructor
  · intro h
    exact (div_eq_zero_iff.mp h).resolve_right hprod
  · intro h
    rw [h, zero_div]
