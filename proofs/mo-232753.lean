import OMAStatements.S_mo_232753

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ hθ
  have hcompat : ∀ (k : K) (n : N) (a : A), β k (α n a) = α (γ k n) (β k a) := by
    intro k n a
    have hmul := map_mul (θ k) (⟨1, n⟩ : A ⋊[α] N) (⟨a, 1⟩ : A ⋊[α] N)
    have hlhs : (⟨1, n⟩ : A ⋊[α] N) * ⟨a, 1⟩ = ⟨α n a, n⟩ := by
      ext <;> simp
    rw [hlhs, hθ k (α n a) n, hθ k 1 n, hθ k a 1] at hmul
    have hleft := congr_arg SemidirectProduct.left hmul
    simpa using hleft
  let δ : (N ⋊[γ] K) →* MulAut A :=
    { toFun := fun p => α p.left * β p.right
      map_one' := by simp
      map_mul' := fun p q => by
        ext a
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, MulAut.mul_apply,
          map_mul]
        rw [hcompat p.right q.left (β q.right a)] }
  let e : ((A ⋊[α] N) ⋊[θ] K) ≃* (A ⋊[δ] (N ⋊[γ] K)) :=
    { toFun := fun x => ⟨x.left.left, ⟨x.left.right, x.right⟩⟩
      invFun := fun y => ⟨⟨y.left, y.right.left⟩, y.right.right⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      map_mul' := fun ⟨⟨a₁, n₁⟩, k₁⟩ ⟨⟨a₂, n₂⟩, k₂⟩ => by
        ext
        · simp [δ, hθ]
        · simp [hθ]
        · simp }
  refine ⟨δ, e, ?_, ?_⟩
  · intro n k a; rfl
  · intro a n k; rfl
