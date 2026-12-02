import OMAStatements.S_mo_235694

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235694.main) := by
  intro h
  let t : TopologicalSpace (Multiplicative ℤ) :=
    { IsOpen := fun s => ∀ a b : ℤ, Multiplicative.ofAdd a ∈ s → a ≤ b → Multiplicative.ofAdd b ∈ s
      isOpen_univ := fun _ _ _ _ => trivial
      isOpen_inter := fun _ _ hs ht a b ⟨ha1, ha2⟩ hab => ⟨hs a b ha1 hab, ht a b ha2 hab⟩
      isOpen_sUnion := fun _ hS a b ⟨s, hsS, has⟩ hab => ⟨s, hsS, hS s hsS a b has hab⟩ }
  have h1 := (@h (Multiplicative ℤ) _ t).1
  have hleft : ∀ g : Multiplicative ℤ, @Continuous (Multiplicative ℤ) (Multiplicative ℤ) t t (fun x => g * x) := by
    intro g
    rw [continuous_def]
    intro s hs a b ha hab
    have hga : g * Multiplicative.ofAdd a = Multiplicative.ofAdd (Multiplicative.toAdd g + a) := by
      rw [ofAdd_add, ofAdd_toAdd]
    have hgb : g * Multiplicative.ofAdd b = Multiplicative.ofAdd (Multiplicative.toAdd g + b) := by
      rw [ofAdd_add, ofAdd_toAdd]
    change g * Multiplicative.ofAdd a ∈ s at ha
    change g * Multiplicative.ofAdd b ∈ s
    rw [hga] at ha
    rw [hgb]
    exact hs (Multiplicative.toAdd g + a) (Multiplicative.toAdd g + b) ha (by omega)
  have hright : ∀ g : Multiplicative ℤ, @Continuous (Multiplicative ℤ) (Multiplicative ℤ) t t (fun x => x * g) := by
    intro g
    have heq : (fun x : Multiplicative ℤ => x * g) = (fun x => g * x) := by
      ext x
      exact mul_comm x g
    rw [heq]
    exact hleft g
  have hinv := h1 hleft hright
  let U : Set (Multiplicative ℤ) := {x | (0 : ℤ) ≤ Multiplicative.toAdd x}
  have hU : @IsOpen (Multiplicative ℤ) t U := by
    intro a b ha hab
    simp only [U, Set.mem_setOf_eq, toAdd_ofAdd] at ha ⊢
    omega
  have hpre : @IsOpen (Multiplicative ℤ) t ((fun x : Multiplicative ℤ => x⁻¹) ⁻¹' U) :=
    hinv.isOpen_preimage U hU
  have h0 : Multiplicative.ofAdd (0 : ℤ) ∈ (fun x : Multiplicative ℤ => x⁻¹) ⁻¹' U := by
    simp [U]
  have hbad := hpre 0 1 h0 (by omega)
  simp only [Set.mem_preimage, U, Set.mem_setOf_eq, toAdd_inv, toAdd_ofAdd] at hbad
  omega
