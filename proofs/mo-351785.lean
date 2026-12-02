import OMAStatements.S_mo_351785

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  have hsign_mul : ∀ {n : ℕ} (a b : Equiv.Perm (Fin n)),
      OMA.S_mo_351785.sign (a * b) = OMA.S_mo_351785.sign a * OMA.S_mo_351785.sign b := by
    intro n a b
    simp [OMA.S_mo_351785.sign, map_mul]
  constructor
  · intro n r T τ
    simp only [OMA.S_mo_351785.cayley]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
      Equiv.piCongrRight fun j => Equiv.mulLeft (τ j)
    apply Fintype.sum_equiv e
    intro σ
    change (∏ j : Fin r, OMA.S_mo_351785.sign (σ j)) *
        (∏ i : Fin n, T (fun j => τ j ((σ j) i))) =
      (∏ j : Fin r, OMA.S_mo_351785.sign (τ j)) *
        ((∏ j : Fin r, OMA.S_mo_351785.sign (τ j * σ j)) *
          ∏ i : Fin n, T (fun j => τ j ((σ j) i)))
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [hsign_mul, ← mul_assoc]
    have hs : OMA.S_mo_351785.sign (τ j) * OMA.S_mo_351785.sign (τ j) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (τ j)) with h | h <;>
        norm_num [OMA.S_mo_351785.sign, h]
    rw [hs, one_mul]
  · intro n r T hn hr
    let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hs_sign : OMA.S_mo_351785.sign s = -1 := by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h
        omega
      simp [OMA.S_mo_351785.sign, s, Equiv.Perm.sign_swap hne]
    let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
      Equiv.piCongrRight fun _ => Equiv.mulRight s
    have hneg : OMA.S_mo_351785.cayley n r T = -OMA.S_mo_351785.cayley n r T := by
      simp only [OMA.S_mo_351785.cayley, ← neg_div]
      congr 1
      rw [← Finset.sum_neg_distrib]
      rw [← Fintype.sum_equiv e]
      intro σ
      simp only [e, Equiv.piCongrRight_apply, Equiv.coe_mulRight]
      have hprod1 : ∏ j : Fin r, OMA.S_mo_351785.sign (σ j * s) =
          -(∏ j : Fin r, OMA.S_mo_351785.sign (σ j)) := by
        simp_rw [hsign_mul, hs_sign, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, hr.neg_one_pow]
        ring
      have hprod2 : ∏ i : Fin n, T (fun j => (σ j * s) i) = ∏ i : Fin n, T (fun j => σ j i) := by
        exact Fintype.prod_equiv s _ _ fun i => rfl
      change _ = (∏ j : Fin r, OMA.S_mo_351785.sign (σ j * s)) *
        ∏ i : Fin n, T (fun j => (σ j * s) i)
      rw [hprod1, hprod2, neg_mul]
    linarith
