import OMAStatements.S_mo_376403

open OMA.S_mo_376403 Ordinal Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_376403.main := by
  intro α hlim hcard
  classical
  have hα_pos : 0 < α := hlim.bot_lt
  have hcount : Countable (Set.Iio α) := by
    rw [Set.countable_coe_iff, ← Cardinal.le_aleph0_iff_set_countable]
    rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]
    exact hcard
  letI : Countable (Set.Iio α) := hcount
  letI : Nonempty (Set.Iio α) := ⟨⟨0, hα_pos⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α)
  let a : ℕ → Ordinal.{0} := Nat.rec 0 fun n prev =>
    max (Order.succ prev) (Order.succ (e n).val)
  have ha_lt : ∀ n : ℕ, a n < α := by
    intro n
    induction n with
    | zero => exact hα_pos
    | succ n ih =>
      dsimp only [a]
      exact max_lt (hlim.succ_lt ih) (hlim.succ_lt (e n).property)
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    dsimp only [a]
    exact lt_of_lt_of_le (Order.lt_succ (a n)) (le_max_left _ _)
  have ha_cofinal : ∀ δ < α, ∃ n : ℕ, δ ≤ a n := by
    intro δ hδ
    obtain ⟨n, hn⟩ := he ⟨δ, hδ⟩
    refine ⟨n + 1, ?_⟩
    dsimp only [a]
    have h1 : δ < Order.succ (e n).val := by
      rw [hn]; exact Order.lt_succ δ
    exact le_of_lt (lt_of_lt_of_le h1 (le_max_right _ _))
  let f : Ordinal.{0} → Ordinal.{0} := fun β =>
    if h : ∃ n : ℕ, β ≤ a (n + 1) then a (Nat.find h) else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    dsimp only [f]
    split_ifs with h
    · exact ha_lt (Nat.find h)
    · exact hα_pos
  · intro β hβ0 hβα
    dsimp only [f]
    have hex : ∃ n : ℕ, β ≤ a (n + 1) := by
      obtain ⟨n, hn⟩ := ha_cofinal β hβα
      exact ⟨n, le_trans hn (ha_strict.monotone (Nat.le_succ n))⟩
    rw [dif_pos hex]
    by_cases h0 : Nat.find hex = 0
    · rw [h0]
      exact hβ0
    · have hprev : ¬ β ≤ a ((Nat.find hex - 1) + 1) :=
        Nat.find_min hex (by omega)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hprev
      exact lt_of_not_ge hprev
  · intro β γ hβγ hγα
    have hβα : β < α := lt_of_le_of_lt hβγ hγα
    have hexβ : ∃ n : ℕ, β ≤ a (n + 1) := by
      obtain ⟨n, hn⟩ := ha_cofinal β hβα
      exact ⟨n, le_trans hn (ha_strict.monotone (Nat.le_succ n))⟩
    have hexγ : ∃ n : ℕ, γ ≤ a (n + 1) := by
      obtain ⟨n, hn⟩ := ha_cofinal γ hγα
      exact ⟨n, le_trans hn (ha_strict.monotone (Nat.le_succ n))⟩
    dsimp only [f]
    rw [dif_pos hexβ, dif_pos hexγ]
    apply ha_strict.monotone
    exact Nat.find_min' hexβ (le_trans hβγ (Nat.find_spec hexγ))
  · intro δ hδ
    obtain ⟨n, hn⟩ := ha_cofinal δ hδ
    refine ⟨a (n + 1), ha_lt (n + 1), ?_⟩
    have hex : ∃ m : ℕ, a (n + 1) ≤ a (m + 1) := ⟨n, le_rfl⟩
    dsimp only [f]
    rw [dif_pos hex]
    have hfind : n ≤ Nat.find hex := by
      by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec hex
      have hlt2 : a (Nat.find hex + 1) < a (n + 1) := ha_strict (Nat.add_lt_add_right hlt 1)
      exact not_lt_of_ge hspec hlt2
    exact le_trans hn (ha_strict.monotone hfind)
