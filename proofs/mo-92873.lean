import OMAStatements.S_mo_92873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92873.main := by
  constructor
  · intro n m anchor u v k B
    constructor
    · rintro ⟨x, hxanc, hxv, hsum⟩
      let j : Fin m → ℕ := fun e => Nat.find (k.covers (x (v e) - x (u e)))
      refine ⟨j, ?_, fun i => (x i : ℝ), by simp [hxanc], ?_⟩
      · simpa only [OMA.S_mo_92873.cost, j] using hsum
      · intro e
        constructor
        · have h1 : x (u e) + 1 ≤ x (v e) := hxv e
          dsimp only
          exact_mod_cast h1
        · intro r hr
          have hspec : (((x (v e) - x (u e) : ℤ) : ℝ) : WithTop ℝ) < k.cutoff (j e) :=
            Nat.find_spec (k.covers (x (v e) - x (u e)))
          rw [hr] at hspec
          have hlt : ((x (v e) - x (u e) : ℤ) : ℝ) < r := WithTop.coe_lt_coe.mp hspec
          have hceil : (x (v e) - x (u e) : ℤ) < ⌈r⌉ := by
            have := lt_of_lt_of_le hlt (Int.le_ceil r)
            exact_mod_cast this
          have hle_int : x (v e) - x (u e) ≤ ⌈r⌉ - 1 := by omega
          have hle_real : (x (v e) : ℝ) - (x (u e) : ℝ) ≤ ((⌈r⌉ - 1 : ℤ) : ℝ) := by
            exact_mod_cast hle_int
          linarith
    · rintro ⟨j, hj, y, hyanc, hye⟩
      let x : Fin n → ℤ := fun i => ⌊y i⌋
      refine ⟨x, by simp [x, hyanc], ?_, ?_⟩
      · intro e
        have h1 : y (u e) + 1 ≤ y (v e) := (hye e).1
        have h2 : ⌊y (u e) + (1 : ℤ)⌋ ≤ ⌊y (v e)⌋ := Int.floor_mono (by simpa using h1)
        rw [Int.floor_add_intCast] at h2
        dsimp only [x]
        omega
      · refine le_trans ?_ hj
        refine Finset.sum_le_sum fun e _ => ?_
        simp only [OMA.S_mo_92873.cost]
        have hlt : (((x (v e) - x (u e) : ℤ) : ℝ) : WithTop ℝ) < k.cutoff (j e) := by
          cases hcut : k.cutoff (j e) with
          | top => exact WithTop.coe_lt_top _
          | coe r =>
            rw [WithTop.coe_lt_coe]
            have hle := (hye e).2 r hcut
            have hfl : ⌊y (v e)⌋ ≤ ⌊y (u e) + ((⌈r⌉ - 1 : ℤ) : ℝ)⌋ := Int.floor_mono hle
            rw [Int.floor_add_intCast] at hfl
            have hdiff : x (v e) - x (u e) ≤ ⌈r⌉ - 1 := by simp only [x]; omega
            have hdiffR : ((x (v e) - x (u e) : ℤ) : ℝ) ≤ (⌈r⌉ : ℝ) - 1 := by
              have : ((x (v e) - x (u e) : ℤ) : ℝ) ≤ ((⌈r⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hdiff
              simpa using this
            have hceil_lt : (⌈r⌉ : ℝ) - 1 < r := by
              have := Int.ceil_lt_add_one r
              linarith
            linarith
        have hfind : Nat.find (k.covers (x (v e) - x (u e))) ≤ j e := Nat.find_min' _ hlt
        omega
  · let x : Fin 7 → ℝ := ![1, 1, 5 / 2, 4, 4, 6, 6]
    refine ⟨x, rfl, ?_, rfl, ?_, ?_⟩
    · intro g hg
      simp only [OMA.S_mo_92873.exampleGaps, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [x] <;> norm_num
    · intro hall
      rcases hall 2 with ⟨z, hz⟩
      have h2 : (5 / 2 : ℝ) = (z : ℝ) := by simpa [x] using hz
      have h5 : (5 : ℤ) = 2 * z := by
        have : (5 : ℝ) = (2 * z : ℤ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · intro y _ _
      have hlhs : ((OMA.S_mo_92873.exampleGaps x).map (fun g => if g < 10 then (1 : ℕ) else 2)).sum = 6 := by
        simp [OMA.S_mo_92873.exampleGaps, x] <;> norm_num
      rw [hlhs]
      simp only [OMA.S_mo_92873.exampleGaps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hge1 : ∀ g : ℝ, 1 ≤ (if g < 10 then (1 : ℕ) else 2) := fun g => by split_ifs <;> omega
      have h1 := hge1 (y 2 - y 0)
      have h2 := hge1 (y 3 - y 2)
      have h3 := hge1 (y 5 - y 3)
      have h4 := hge1 (y 2 - y 1)
      have h5 := hge1 (y 4 - y 2)
      have h6 := hge1 (y 6 - y 4)
      omega
