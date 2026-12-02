import OMAStatements.S_mo_207096
import Mathlib

open scoped Pointwise

private lemma NP_add {n : ℕ} (S T : Finset (Fin n → ℕ)) :
    OMA.S_mo_207096.NP (S + T) =
      {v | ∃ x ∈ OMA.S_mo_207096.NP S, ∃ y ∈ OMA.S_mo_207096.NP T, v = x + y} := by
  classical
  ext v
  constructor
  · rintro ⟨hv0, e, he0, he1, hev⟩
    have hmem : ∀ u ∈ S + T, ∃ p : (Fin n → ℕ) × (Fin n → ℕ), p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = u := by
      intro u hu
      rcases Finset.mem_add.1 hu with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a, b), ha, hb, rfl⟩
    choose f hf using hmem
    let fa : (Fin n → ℕ) → (Fin n → ℕ) := fun u => if hu : u ∈ S + T then (f u hu).1 else 0
    let fb : (Fin n → ℕ) → (Fin n → ℕ) := fun u => if hu : u ∈ S + T then (f u hu).2 else 0
    let c : (Fin n → ℕ) → ℚ := fun a => ∑ u ∈ (S + T).filter (fun u => fa u = a), e u
    let d : (Fin n → ℕ) → ℚ := fun b => ∑ u ∈ (S + T).filter (fun u => fb u = b), e u
    have hc0 : ∀ a ∈ S, 0 ≤ c a := fun a _ =>
      Finset.sum_nonneg fun u hu => he0 u (Finset.mem_filter.1 hu).1
    have hd0 : ∀ b ∈ T, 0 ≤ d b := fun b _ =>
      Finset.sum_nonneg fun u hu => he0 u (Finset.mem_filter.1 hu).1
    have hc1 : ∑ a ∈ S, c a = 1 := by
      rw [← he1]
      exact Finset.sum_fiberwise_of_maps_to (g := fa) (fun u hu => by simpa only [fa, dif_pos hu] using (hf u hu).1) e
    have hd1 : ∑ b ∈ T, d b = 1 := by
      rw [← he1]
      exact Finset.sum_fiberwise_of_maps_to (g := fb) (fun u hu => by simpa only [fb, dif_pos hu] using (hf u hu).2.1) e
    let x : Fin n → ℚ := fun j => ∑ a ∈ S, c a * (a j : ℚ)
    let y : Fin n → ℚ := fun j => v j - x j
    have hx_sum : ∀ j : Fin n, ∑ a ∈ S, c a * (a j : ℚ) = ∑ u ∈ S + T, e u * (fa u j : ℚ) := by
      intro j
      calc ∑ a ∈ S, c a * (a j : ℚ)
          = ∑ a ∈ S, ∑ u ∈ (S + T).filter (fun u => fa u = a), e u * (a j : ℚ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ a ∈ S, ∑ u ∈ (S + T).filter (fun u => fa u = a), e u * (fa u j : ℚ) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u hu => ?_
            rw [(Finset.mem_filter.1 hu).2]
        _ = ∑ u ∈ S + T, e u * (fa u j : ℚ) :=
            Finset.sum_fiberwise_of_maps_to (g := fa) (fun u hu => by simpa only [fa, dif_pos hu] using (hf u hu).1) _
    have hy_sum : ∀ j : Fin n, ∑ b ∈ T, d b * (b j : ℚ) = ∑ u ∈ S + T, e u * (fb u j : ℚ) := by
      intro j
      calc ∑ b ∈ T, d b * (b j : ℚ)
          = ∑ b ∈ T, ∑ u ∈ (S + T).filter (fun u => fb u = b), e u * (b j : ℚ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ b ∈ T, ∑ u ∈ (S + T).filter (fun u => fb u = b), e u * (fb u j : ℚ) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u hu => ?_
            rw [(Finset.mem_filter.1 hu).2]
        _ = ∑ u ∈ S + T, e u * (fb u j : ℚ) :=
            Finset.sum_fiberwise_of_maps_to (g := fb) (fun u hu => by simpa only [fb, dif_pos hu] using (hf u hu).2.1) _
    have hxy_le : ∀ j : Fin n, x j + ∑ b ∈ T, d b * (b j : ℚ) ≤ v j := by
      intro j
      dsimp [x]
      rw [hx_sum j, hy_sum j, ← Finset.sum_add_distrib]
      have hEq : ∑ u ∈ S + T, (e u * (fa u j : ℚ) + e u * (fb u j : ℚ)) =
          ∑ u ∈ S + T, e u * (u j : ℚ) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hadd : fa u j + fb u j = u j := by
          have := congr_fun (hf u hu).2.2 j
          simpa [fa, fb, hu] using this
        rw [← mul_add]
        congr 1
        exact_mod_cast hadd
      rw [hEq]
      exact hev j
    have hx_nonneg : ∀ j : Fin n, 0 ≤ x j := fun j =>
      Finset.sum_nonneg fun a ha => mul_nonneg (hc0 a ha) (Nat.cast_nonneg _)
    have hyd_nonneg : ∀ j : Fin n, 0 ≤ ∑ b ∈ T, d b * (b j : ℚ) := fun j =>
      Finset.sum_nonneg fun b hb => mul_nonneg (hd0 b hb) (Nat.cast_nonneg _)
    refine ⟨x, ⟨hx_nonneg, c, hc0, hc1, fun _ => le_rfl⟩,
      y, ⟨fun j => by linarith [hxy_le j, hyd_nonneg j], d, hd0, hd1,
        fun j => by linarith [hxy_le j]⟩, ?_⟩
    ext j
    simp [y]
  · rintro ⟨x, ⟨hx0, c, hc0, hc1, hcx⟩, y, ⟨hy0, d, hd0, hd1, hdy⟩, rfl⟩
    let e : (Fin n → ℕ) → ℚ :=
      fun u => ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = u), c p.1 * d p.2
    have he0 : ∀ u ∈ S + T, 0 ≤ e u := fun u _ =>
      Finset.sum_nonneg fun p hp => by
        have hp' := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
        exact mul_nonneg (hc0 p.1 hp'.1) (hd0 p.2 hp'.2)
    have hmap : ∀ p ∈ S ×ˢ T, p.1 + p.2 ∈ S + T := fun p hp => by
      have hp' := Finset.mem_product.1 hp
      exact Finset.add_mem_add hp'.1 hp'.2
    have he1 : ∑ u ∈ S + T, e u = 1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to hmap (fun p : (Fin n → ℕ) × (Fin n → ℕ) => c p.1 * d p.2)
      rw [hfib, Finset.sum_product, ← Finset.sum_mul_sum, hc1, hd1, mul_one]
    refine ⟨fun j => add_nonneg (hx0 j) (hy0 j), e, he0, he1, fun j => ?_⟩
    have hsum : ∑ u ∈ S + T, e u * (u j : ℚ) =
        (∑ a ∈ S, c a * (a j : ℚ)) + ∑ b ∈ T, d b * (b j : ℚ) := by
      calc ∑ u ∈ S + T, e u * (u j : ℚ)
          = ∑ u ∈ S + T, ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = u),
              c p.1 * d p.2 * (u j : ℚ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ u ∈ S + T, ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = u),
              c p.1 * d p.2 * ((p.1 j : ℚ) + (p.2 j : ℚ)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p hp => ?_
            have hadd : p.1 j + p.2 j = u j := congr_fun (Finset.mem_filter.1 hp).2 j
            congr 1
            exact_mod_cast hadd.symm
        _ = ∑ p ∈ S ×ˢ T, c p.1 * d p.2 * ((p.1 j : ℚ) + (p.2 j : ℚ)) :=
            Finset.sum_fiberwise_of_maps_to hmap _
        _ = ∑ a ∈ S, ∑ b ∈ T, (c a * (a j : ℚ) * d b + c a * (d b * (b j : ℚ))) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ a ∈ S, c a * (a j : ℚ)) * (∑ b ∈ T, d b) +
            (∑ a ∈ S, c a) * (∑ b ∈ T, d b * (b j : ℚ)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ a ∈ S, c a * (a j : ℚ)) + ∑ b ∈ T, d b * (b j : ℚ) := by
            rw [hc1, hd1, mul_one, one_mul]
    rw [hsum]
    exact add_le_add (hcx j) (hdy j)

private lemma NP_convex_two {n : ℕ} {A : Finset (Fin n → ℕ)}
    {x₁ x₂ : Fin n → ℚ} (hx₁ : x₁ ∈ OMA.S_mo_207096.NP A) (hx₂ : x₂ ∈ OMA.S_mo_207096.NP A) :
    (1 / 2 : ℚ) • (x₁ + x₂) ∈ OMA.S_mo_207096.NP A := by
  rcases hx₁ with ⟨h10, c₁, hc10, hc11, hc1v⟩
  rcases hx₂ with ⟨h20, c₂, hc20, hc21, hc2v⟩
  refine ⟨fun j => by simp; linarith [h10 j, h20 j], fun a => (c₁ a + c₂ a) / 2,
    fun a ha => by linarith [hc10 a ha, hc20 a ha], ?_, fun j => ?_⟩
  · have : ∑ a ∈ A, (c₁ a + c₂ a) / 2 = ((∑ a ∈ A, c₁ a) + ∑ a ∈ A, c₂ a) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    rw [this, hc11, hc21]
    norm_num
  · have : ∑ a ∈ A, (c₁ a + c₂ a) / 2 * (a j : ℚ) =
        ((∑ a ∈ A, c₁ a * (a j : ℚ)) + ∑ a ∈ A, c₂ a * (a j : ℚ)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith [hc1v j, hc2v j]

private lemma NP_convex_three {n : ℕ} {B : Finset (Fin n → ℕ)}
    {y₁ y₂ y₃ : Fin n → ℚ} (hy₁ : y₁ ∈ OMA.S_mo_207096.NP B)
    (hy₂ : y₂ ∈ OMA.S_mo_207096.NP B) (hy₃ : y₃ ∈ OMA.S_mo_207096.NP B) :
    (1 / 3 : ℚ) • (y₁ + y₂ + y₃) ∈ OMA.S_mo_207096.NP B := by
  rcases hy₁ with ⟨h10, c₁, hc10, hc11, hc1v⟩
  rcases hy₂ with ⟨h20, c₂, hc20, hc21, hc2v⟩
  rcases hy₃ with ⟨h30, c₃, hc30, hc31, hc3v⟩
  refine ⟨fun j => by simp; linarith [h10 j, h20 j, h30 j],
    fun b => (c₁ b + c₂ b + c₃ b) / 3,
    fun b hb => by linarith [hc10 b hb, hc20 b hb, hc30 b hb], ?_, fun j => ?_⟩
  · have : ∑ b ∈ B, (c₁ b + c₂ b + c₃ b) / 3 =
        ((∑ b ∈ B, c₁ b) + (∑ b ∈ B, c₂ b) + ∑ b ∈ B, c₃ b) / 3 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [this, hc11, hc21, hc31]
    norm_num
  · have : ∑ b ∈ B, (c₁ b + c₂ b + c₃ b) / 3 * (b j : ℚ) =
        ((∑ b ∈ B, c₁ b * (b j : ℚ)) + (∑ b ∈ B, c₂ b * (b j : ℚ)) +
          ∑ b ∈ B, c₃ b * (b j : ℚ)) / 3 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith [hc1v j, hc2v j, hc3v j]

theorem OMA.solution : type_of% @OMA.S_mo_207096.main := by
  intro n A B
  ext v
  simp only [NP_add, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, y, ⟨y₁₂, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, y₃, hy₃, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℚ) • (x₁ + x₂), NP_convex_two hx₁ hx₂,
      (1 / 3 : ℚ) • (y₁ + y₂ + y₃), NP_convex_three hy₁ hy₂ hy₃, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x + x, ⟨x, hx, x, hx, rfl⟩, y + y + y, ⟨y + y, ⟨y, hy, y, hy, rfl⟩, y, hy, rfl⟩, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
