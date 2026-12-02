import OMAStatements.S_mo_23916

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hz1 : (202000 : ZMod 622300) ^ 102007 = (86500 : ZMod 622300) := by
    have hsq : ∀ (x y : ZMod 622300) (k : ℕ), x * y ^ (2 * k) = x * (y * y) ^ k := fun x y k => by rw [pow_mul, sq]
    have hodd : ∀ (x y : ZMod 622300) (k : ℕ), x * y ^ (2 * k + 1) = (x * y) * (y * y) ^ k := fun x y k => by rw [pow_succ, pow_mul, sq]; ring
    suffices (1 : ZMod 622300) * (202000 : ZMod 622300) ^ 102007 = (86500 : ZMod 622300) by rw [one_mul] at this; exact this
    rw [show (102007 : ℕ) = 2 * 51003 + 1 from rfl, hodd]
    rw [show (1 : ZMod 622300) * (202000 : ZMod 622300) = (202000 : ZMod 622300) by decide]
    rw [show (202000 : ZMod 622300) * (202000 : ZMod 622300) = (411300 : ZMod 622300) by decide]
    rw [show (51003 : ℕ) = 2 * 25501 + 1 from rfl, hodd]
    rw [show (202000 : ZMod 622300) * (411300 : ZMod 622300) = (571600 : ZMod 622300) by decide]
    rw [show (411300 : ZMod 622300) * (411300 : ZMod 622300) = (413400 : ZMod 622300) by decide]
    rw [show (25501 : ℕ) = 2 * 12750 + 1 from rfl, hodd]
    rw [show (571600 : ZMod 622300) * (413400 : ZMod 622300) = (306300 : ZMod 622300) by decide]
    rw [show (413400 : ZMod 622300) * (413400 : ZMod 622300) = (422500 : ZMod 622300) by decide]
    rw [show (12750 : ℕ) = 2 * 6375 from rfl, hsq]
    rw [show (422500 : ZMod 622300) * (422500 : ZMod 622300) = (117300 : ZMod 622300) by decide]
    rw [show (6375 : ℕ) = 2 * 3187 + 1 from rfl, hodd]
    rw [show (306300 : ZMod 622300) * (117300 : ZMod 622300) = (499500 : ZMod 622300) by decide]
    rw [show (117300 : ZMod 622300) * (117300 : ZMod 622300) = (237000 : ZMod 622300) by decide]
    rw [show (3187 : ℕ) = 2 * 1593 + 1 from rfl, hodd]
    rw [show (499500 : ZMod 622300) * (237000 : ZMod 622300) = (126400 : ZMod 622300) by decide]
    rw [show (237000 : ZMod 622300) * (237000 : ZMod 622300) = (202000 : ZMod 622300) by decide]
    rw [show (1593 : ℕ) = 2 * 796 + 1 from rfl, hodd]
    rw [show (126400 : ZMod 622300) * (202000 : ZMod 622300) = (453300 : ZMod 622300) by decide]
    rw [show (202000 : ZMod 622300) * (202000 : ZMod 622300) = (411300 : ZMod 622300) by decide]
    rw [show (796 : ℕ) = 2 * 398 from rfl, hsq]
    rw [show (411300 : ZMod 622300) * (411300 : ZMod 622300) = (413400 : ZMod 622300) by decide]
    rw [show (398 : ℕ) = 2 * 199 from rfl, hsq]
    rw [show (413400 : ZMod 622300) * (413400 : ZMod 622300) = (422500 : ZMod 622300) by decide]
    rw [show (199 : ℕ) = 2 * 99 + 1 from rfl, hodd]
    rw [show (453300 : ZMod 622300) * (422500 : ZMod 622300) = (202000 : ZMod 622300) by decide]
    rw [show (422500 : ZMod 622300) * (422500 : ZMod 622300) = (117300 : ZMod 622300) by decide]
    rw [show (99 : ℕ) = 2 * 49 + 1 from rfl, hodd]
    rw [show (202000 : ZMod 622300) * (117300 : ZMod 622300) = (527500 : ZMod 622300) by decide]
    rw [show (117300 : ZMod 622300) * (117300 : ZMod 622300) = (237000 : ZMod 622300) by decide]
    rw [show (49 : ℕ) = 2 * 24 + 1 from rfl, hodd]
    rw [show (527500 : ZMod 622300) * (237000 : ZMod 622300) = (541500 : ZMod 622300) by decide]
    rw [show (237000 : ZMod 622300) * (237000 : ZMod 622300) = (202000 : ZMod 622300) by decide]
    rw [show (24 : ℕ) = 2 * 12 from rfl, hsq]
    rw [show (202000 : ZMod 622300) * (202000 : ZMod 622300) = (411300 : ZMod 622300) by decide]
    rw [show (12 : ℕ) = 2 * 6 from rfl, hsq]
    rw [show (411300 : ZMod 622300) * (411300 : ZMod 622300) = (413400 : ZMod 622300) by decide]
    rw [show (6 : ℕ) = 2 * 3 from rfl, hsq]
    rw [show (413400 : ZMod 622300) * (413400 : ZMod 622300) = (422500 : ZMod 622300) by decide]
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, hodd]
    rw [show (541500 : ZMod 622300) * (422500 : ZMod 622300) = (133400 : ZMod 622300) by decide]
    rw [show (422500 : ZMod 622300) * (422500 : ZMod 622300) = (117300 : ZMod 622300) by decide]
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, hodd]
    rw [show (133400 : ZMod 622300) * (117300 : ZMod 622300) = (86500 : ZMod 622300) by decide]
    rw [show (117300 : ZMod 622300) * (117300 : ZMod 622300) = (237000 : ZMod 622300) by decide]
    rw [pow_zero, mul_one]
  have hz2 : (113317 : ZMod 622301) ^ 86500 = (151627 : ZMod 622301) := by
    have hsq : ∀ (x y : ZMod 622301) (k : ℕ), x * y ^ (2 * k) = x * (y * y) ^ k := fun x y k => by rw [pow_mul, sq]
    have hodd : ∀ (x y : ZMod 622301) (k : ℕ), x * y ^ (2 * k + 1) = (x * y) * (y * y) ^ k := fun x y k => by rw [pow_succ, pow_mul, sq]; ring
    suffices (1 : ZMod 622301) * (113317 : ZMod 622301) ^ 86500 = (151627 : ZMod 622301) by rw [one_mul] at this; exact this
    rw [show (86500 : ℕ) = 2 * 43250 from rfl, hsq]
    rw [show (113317 : ZMod 622301) * (113317 : ZMod 622301) = (183655 : ZMod 622301) by decide]
    rw [show (43250 : ℕ) = 2 * 21625 from rfl, hsq]
    rw [show (183655 : ZMod 622301) * (183655 : ZMod 622301) = (444825 : ZMod 622301) by decide]
    rw [show (21625 : ℕ) = 2 * 10812 + 1 from rfl, hodd]
    rw [show (1 : ZMod 622301) * (444825 : ZMod 622301) = (444825 : ZMod 622301) by decide]
    rw [show (444825 : ZMod 622301) * (444825 : ZMod 622301) = (587762 : ZMod 622301) by decide]
    rw [show (10812 : ℕ) = 2 * 5406 from rfl, hsq]
    rw [show (587762 : ZMod 622301) * (587762 : ZMod 622301) = (613805 : ZMod 622301) by decide]
    rw [show (5406 : ℕ) = 2 * 2703 from rfl, hsq]
    rw [show (613805 : ZMod 622301) * (613805 : ZMod 622301) = (617401 : ZMod 622301) by decide]
    rw [show (2703 : ℕ) = 2 * 1351 + 1 from rfl, hodd]
    rw [show (444825 : ZMod 622301) * (617401 : ZMod 622301) = (277903 : ZMod 622301) by decide]
    rw [show (617401 : ZMod 622301) * (617401 : ZMod 622301) = (362562 : ZMod 622301) by decide]
    rw [show (1351 : ℕ) = 2 * 675 + 1 from rfl, hodd]
    rw [show (277903 : ZMod 622301) * (362562 : ZMod 622301) = (312576 : ZMod 622301) by decide]
    rw [show (362562 : ZMod 622301) * (362562 : ZMod 622301) = (74410 : ZMod 622301) by decide]
    rw [show (675 : ℕ) = 2 * 337 + 1 from rfl, hodd]
    rw [show (312576 : ZMod 622301) * (74410 : ZMod 622301) = (280285 : ZMod 622301) by decide]
    rw [show (74410 : ZMod 622301) * (74410 : ZMod 622301) = (236103 : ZMod 622301) by decide]
    rw [show (337 : ℕ) = 2 * 168 + 1 from rfl, hodd]
    rw [show (280285 : ZMod 622301) * (236103 : ZMod 622301) = (18714 : ZMod 622301) by decide]
    rw [show (236103 : ZMod 622301) * (236103 : ZMod 622301) = (147631 : ZMod 622301) by decide]
    rw [show (168 : ℕ) = 2 * 84 from rfl, hsq]
    rw [show (147631 : ZMod 622301) * (147631 : ZMod 622301) = (64238 : ZMod 622301) by decide]
    rw [show (84 : ℕ) = 2 * 42 from rfl, hsq]
    rw [show (64238 : ZMod 622301) * (64238 : ZMod 622301) = (42713 : ZMod 622301) by decide]
    rw [show (42 : ℕ) = 2 * 21 from rfl, hsq]
    rw [show (42713 : ZMod 622301) * (42713 : ZMod 622301) = (436138 : ZMod 622301) by decide]
    rw [show (21 : ℕ) = 2 * 10 + 1 from rfl, hodd]
    rw [show (18714 : ZMod 622301) * (436138 : ZMod 622301) = (408917 : ZMod 622301) by decide]
    rw [show (436138 : ZMod 622301) * (436138 : ZMod 622301) = (97578 : ZMod 622301) by decide]
    rw [show (10 : ℕ) = 2 * 5 from rfl, hsq]
    rw [show (97578 : ZMod 622301) * (97578 : ZMod 622301) = (260784 : ZMod 622301) by decide]
    rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, hodd]
    rw [show (408917 : ZMod 622301) * (260784 : ZMod 622301) = (266966 : ZMod 622301) by decide]
    rw [show (260784 : ZMod 622301) * (260784 : ZMod 622301) = (129871 : ZMod 622301) by decide]
    rw [show (2 : ℕ) = 2 * 1 from rfl, hsq]
    rw [show (129871 : ZMod 622301) * (129871 : ZMod 622301) = (252638 : ZMod 622301) by decide]
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, hodd]
    rw [show (266966 : ZMod 622301) * (252638 : ZMod 622301) = (151627 : ZMod 622301) by decide]
    rw [show (252638 : ZMod 622301) * (252638 : ZMod 622301) = (279280 : ZMod 622301) by decide]
    rw [pow_zero, mul_one]
  have hne : (113317 : ZMod 622301) ≠ 0 := by decide
  have hp : Nat.Prime 622301 := by norm_num
  have : Fact (Nat.Prime 622301) := ⟨hp⟩
  have hexp : 202000 ^ 102007 % 622300 = 86500 := by
    have h1 : ((202000 ^ 102007 : ℕ) : ZMod 622300) = ((86500 : ℕ) : ZMod 622300) := by
      rw [Nat.cast_pow]
      exact hz1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have hflt : (113317 : ZMod 622301) ^ 622300 = 1 :=
    ZMod.pow_card_sub_one_eq_one hne
  have hpow : ((113317 ^ (202000 ^ 102007) : ℕ) : ZMod 622301) = ((151627 : ℕ) : ZMod 622301) := by
    push_cast
    change (113317 : ZMod 622301) ^ (202000 ^ 102007) = (151627 : ZMod 622301)
    have hdiv : 202000 ^ 102007 = 622300 * (202000 ^ 102007 / 622300) + 202000 ^ 102007 % 622300 :=
      (Nat.div_add_mod _ _).symm
    rw [hdiv, pow_add, pow_mul, hflt, one_pow, one_mul, hexp]
    exact hz2
  have hval := congrArg ZMod.val hpow
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval
