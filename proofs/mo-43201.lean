import OMAStatements.S_mo_43201

open OMA.S_mo_43201

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f h
  have add_left (a b c : G) :
      f (a + b) c - f c (a + b) = (f a c - f c a) + (f b c - f c b) := by
    have h₁ := h a b c
    have h₂ := h a c b
    have h₃ := h c a b
    rw [add_comm c b, add_comm a c] at h₂
    have hs : (f a (b + c) + f b c) + (f (c + a) b + f a c) +
        (f c (a + b) + f a b) =
        (f (a + b) c + f a b) + (f a (b + c) + f c b) +
          (f (c + a) b + f c a) := by rw [h₁, ← h₂, h₃]
    have hs' := congrArg (fun x : A =>
      x - f a (b + c) - f (c + a) b - f a b - f c (a + b) - f c a - f c b) hs
    convert hs'.symm using 1 <;> abel
  refine ⟨fun g => sub_self _, add_left, ?_⟩
  intro a b c
  have hs := congrArg Neg.neg (add_left b c a)
  convert hs using 1 <;> abel
