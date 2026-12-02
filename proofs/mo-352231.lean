import OMAStatements.S_mo_352231

open TopologicalSpace Cardinal
open scoped Cardinal
open OMA.S_mo_352231

private theorem family_heq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P Q : Opens Y → Opens X} (h : P = Q)
    (f : ∀ x : X, profileFiber P x) (g : ∀ x : X, profileFiber Q x)
    (hv : ∀ x, (f x).1 = (g x).1) : HEq f g := by
  subst Q
  exact heq_of_eq (funext fun x => Subtype.ext (hv x))

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let e : C(X,Y) ≃ (Σ P : Opens Y → Opens X, ∀ x : X, profileFiber P x) :=
    { toFun := fun f => ⟨Opens.comap f, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩
      invFun := fun ⟨P, s⟩ => ⟨fun x => (s x).1, by
        rw [continuous_def]
        intro U hU
        have hpre : (fun x => (s x).1) ⁻¹' U = (P ⟨U, hU⟩ : Set X) :=
          Set.ext fun x => (s x).2 ⟨U, hU⟩
        rw [hpre]
        exact (P ⟨U, hU⟩).2⟩
      left_inv := fun f => ContinuousMap.ext fun _ => rfl
      right_inv := by
        rintro ⟨P, s⟩
        have hP : Opens.comap (⟨fun x => (s x).1, by
          rw [continuous_def]
          intro U hU
          have he : (fun x => (s x).1) ⁻¹' U = (P ⟨U, hU⟩ : Set X) :=
            Set.ext fun x => (s x).2 ⟨U, hU⟩
          rw [he]
          exact (P ⟨U, hU⟩).2⟩ : C(X,Y)) = P := by
          funext U
          exact SetLike.ext fun x => (s x).2 U
        exact Sigma.ext hP (family_heq hP _ _ fun _ => rfl) }
  rw [Cardinal.mk_congr e, Cardinal.mk_sigma]
  simp_rw [Cardinal.mk_pi]
