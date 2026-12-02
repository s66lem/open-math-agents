import OMAStatements.S_mo_179424

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_179424.points
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
  · intro z hz
    simp only [OMA.S_mo_179424.points, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact ⟨hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hzero
    simp only [OMA.S_mo_179424.points, Finset.mem_image, Finset.mem_range] at ha hb hc
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rcases hc with ⟨z, hz, rfl⟩
    have hxy : x ≠ y := fun h => hab (by subst h; rfl)
    have hyz : y ≠ z := fun h => hbc (by subst h; rfl)
    have hzx : z ≠ x := fun h => hca (by subst h; rfl)
    have hmod : ((((x : ℤ) * ((y ^ 2 % p : ℕ) - (z ^ 2 % p : ℕ)) +
        (y : ℤ) * ((z ^ 2 % p : ℕ) - (x ^ 2 % p : ℕ)) +
        (z : ℤ) * ((x ^ 2 % p : ℕ) - (y ^ 2 % p : ℕ))) : ℤ) : ZMod p) = 0 := by
      rw [hzero]; simp
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_mod, Nat.cast_pow] at hmod
    have hfac : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) = 0 := by
      linear_combination hmod
    have hne : ∀ u v : ℕ, u < p → v < p → u ≠ v → (u : ZMod p) - (v : ZMod p) ≠ 0 := by
      intro u v hu hv huv heq
      have h1 : (u : ZMod p) = (v : ZMod p) := sub_eq_zero.mp heq
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at h2
      exact huv h2
    have h1 := hne x y hx hy hxy
    have h2 := hne y z hy hz hyz
    have h3 := hne z x hz hx hzx
    have hprod : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 h2) h3
    exact hprod hfac
