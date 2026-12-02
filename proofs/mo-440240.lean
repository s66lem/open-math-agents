import OMAStatements.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf' hg hg'
  have h := (hf.mul hg').sub (hg.mul hf')
  have heq : f1 * deriv g x + f x * g2 - (g1 * deriv f x + g x * f2) =
      f x * g2 - g x * f2 := by
    rw [hf.deriv, hg.deriv]
    ring
  rwa [heq] at h
