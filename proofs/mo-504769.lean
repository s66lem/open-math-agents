import OMAStatements.S_mo_504769

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro hinj
    rw [eq_bot_iff]
    intro g ⟨hgA, hgB⟩
    rw [Subgroup.mem_bot]
    have h : ((⟨g, hgA⟩ : A) : G) * ((⟨g⁻¹, B.inv_mem hgB⟩ : B) : G) =
        ((⟨1, A.one_mem⟩ : A) : G) * ((⟨1, B.one_mem⟩ : B) : G) := by
      simp
    have heq := @hinj (⟨g, hgA⟩, ⟨g⁻¹, B.inv_mem hgB⟩) (1, 1) h
    exact congrArg Subtype.val (congrArg Prod.fst heq)
  · intro hbot ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    change (a₁ : G) * (b₁ : G) = (a₂ : G) * (b₂ : G) at h
    have hmem : ((a₂ : G)⁻¹ * (a₁ : G)) ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem a₂.2) a₁.2, ?_⟩
      have h' : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
        calc (a₂ : G)⁻¹ * (a₁ : G)
            = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
          _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [h]
          _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
      rw [h']
      exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    rw [hbot, Subgroup.mem_bot] at hmem
    have ha : (a₁ : G) = (a₂ : G) := by
      calc (a₁ : G) = (a₂ : G) * ((a₂ : G)⁻¹ * (a₁ : G)) := by group
        _ = (a₂ : G) * 1 := by rw [hmem]
        _ = (a₂ : G) := mul_one _
    have hb : (b₁ : G) = (b₂ : G) := by
      have h' : (a₂ : G) * (b₁ : G) = (a₂ : G) * (b₂ : G) := calc
        (a₂ : G) * (b₁ : G) = (a₁ : G) * (b₁ : G) := congrArg (· * (b₁ : G)) ha.symm
        _ = _ := h
      exact mul_left_cancel h'
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
