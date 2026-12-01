import Mathlib

namespace OMA.S_mo_245392

open CategoryTheory

/-- Xior1 asks whether the Set-valued covariant functor category of a small
symmetric monoidal category whose opposite is monoidal closed can itself be
made co-closed by a variant of Day convolution. Co-closed means that the
opposite category is monoidal closed.
See https://mathoverflow.net/questions/245392. -/
theorem main :
    ∀ (C : Type) [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]
      [MonoidalClosed Cᵒᵖ],
      ∃ m : MonoidalCategory (C ⥤ Type),
        letI : MonoidalCategory (C ⥤ Type) := m
        Nonempty (MonoidalClosed (C ⥤ Type)ᵒᵖ) := by sorry

end OMA.S_mo_245392
