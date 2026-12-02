import OMAStatements.S_mo_384907

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hα _ a g ha x hx
  set b : G := g * a * g⁻¹
  set y : G := g⁻¹ * x * g
  have hbg : b * g = g * a := by dsimp [b]; group
  have hxg : x * g = g * y := by dsimp [y]; group
  have hy : y * a = a * y := by
    have h1 : g * (y * a) * g⁻¹ = x * b := by
      dsimp [b, y]; group
    have h2 : g * (a * y) * g⁻¹ = b * x := by
      dsimp [b, y]; group
    have h3 : g * (y * a) * g⁻¹ = g * (a * y) * g⁻¹ := h1.trans (hx.trans h2.symm)
    exact mul_left_cancel (mul_right_cancel h3)
  have hya : α y a = α a y := ha y hy
  have e1 : α x b * α (x * b) g = α x (g * a) * α b g := by
    simpa [hbg] using hα x b g
  have e2 : α b x * α (x * b) g = α b (g * y) * α x g := by
    simpa [hx, hxg] using hα b x g
  have e3 : α x g * α (g * y) a = α x (g * a) * α g a := by
    simpa [hxg] using hα x g a
  have e4 : α b g * α (g * a) y = α b (g * y) * α g y := by
    simpa [hbg] using hα b g y
  have e5 : α g y * α (g * y) a = α g (y * a) * α y a := hα g y a
  have e6 : α g a * α (g * a) y = α g (y * a) * α y a := by
    simpa [hy, hya] using hα g a y
  have e56 : α g y * α (g * y) a = α g a * α (g * a) y := e5.trans e6.symm
  have hbig : α x b * (α (x * b) g * α g a * α g y) =
      α b x * (α (x * b) g * α g a * α g y) := by
    calc α x b * (α (x * b) g * α g a * α g y)
        = (α x b * α (x * b) g) * α g a * α g y := by ac_rfl
      _ = (α x (g * a) * α b g) * α g a * α g y := by rw [e1]
      _ = (α x (g * a) * α g a) * α b g * α g y := by ac_rfl
      _ = (α x g * α (g * y) a) * α b g * α g y := by rw [← e3]
      _ = (α g y * α (g * y) a) * α b g * α x g := by ac_rfl
      _ = (α g a * α (g * a) y) * α b g * α x g := by rw [e56]
      _ = (α b g * α (g * a) y) * α g a * α x g := by ac_rfl
      _ = (α b (g * y) * α g y) * α g a * α x g := by rw [e4]
      _ = (α b (g * y) * α x g) * α g a * α g y := by ac_rfl
      _ = (α b x * α (x * b) g) * α g a * α g y := by rw [← e2]
      _ = α b x * (α (x * b) g * α g a * α g y) := by ac_rfl
  exact mul_right_cancel hbig
