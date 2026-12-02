import OMAStatements.S_mo_409078

open Equiv

theorem OMA.solution : type_of% @OMA.S_mo_409078.main := by
  intro m n k counts
  classical
  let A := OMA.S_mo_409078.Colorings m n k counts
  let G := OMA.S_mo_409078.Perms m n
  letI : Fintype A := by
    unfold A OMA.S_mo_409078.Colorings
    exact Fintype.ofFinite _
  letI (g : G) : Fintype (MulAction.fixedBy A g) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient G A) := Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (OMA.S_mo_409078.Perms m n) A
  have hG : Fintype.card (OMA.S_mo_409078.Perms m n) = m.factorial * n.factorial := by
    simp [OMA.S_mo_409078.Perms, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, ← hG, ← hburn]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro A
  constructor
  · intro hA
    have hsmul : g • A = A := hA
    intro x
    have hx := congrFun (congrArg Subtype.val hsmul) (OMA.S_mo_409078.permute g x)
    simpa [HSMul.hSMul, SMul.smul, OMA.S_mo_409078.act] using hx.symm
  · intro hA
    apply Subtype.ext
    funext x
    have hx := hA ((OMA.S_mo_409078.permute g).symm x)
    simpa [HSMul.hSMul, SMul.smul, OMA.S_mo_409078.act] using hx.symm
