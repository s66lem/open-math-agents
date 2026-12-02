import OMAStatements.S_mo_355519
import Mathlib

open OMA.S_mo_355519

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact (hx p hp).1
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact (hx p hp).2
    · rintro ⟨x, hU, hV⟩
      exact ⟨x, fun p hp => ⟨hU p.1 (Finset.mem_image_of_mem _ hp),
        hV p.2 (Finset.mem_image_of_mem _ hp)⟩⟩
  · intro s t
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi),
        fun j hj => hx (Sum.inr j) (Finset.inr_mem_disjSum.mpr hj)⟩
    · rintro ⟨x, hU, hV⟩
      refine ⟨x, ?_⟩
      rintro (i | j) h
      · exact hU i (Finset.inl_mem_disjSum.mp h)
      · exact hV j (Finset.inr_mem_disjSum.mp h)
  · intro s p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
      Finset.mem_image_of_mem _ hp⟩
  · intro s t hs ht
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    constructor
    · ext a
      constructor
      · intro h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_product.mp hp).1
      · intro ha
        exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr ⟨ha, hj⟩, rfl⟩
    · ext b
      constructor
      · intro h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_product.mp hp).2
      · intro hb
        exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_product.mpr ⟨hi, hb⟩, rfl⟩
