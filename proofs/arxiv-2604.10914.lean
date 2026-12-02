import OMAStatements.S_arxiv_2604_10914
import Mathlib

open OMA.S_arxiv_2604_10914
open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_10914.main := by
  intro d hd hmod
  let k := d / 2
  have hk : 3 ≤ k := by dsimp [k]; omega
  have he : Even k := ⟨k / 2, by dsimp [k]; omega⟩
  have hmod12 : ¬ k ≡ 2 [MOD 12] := by
    intro h
    change k % 12 = 2 at h
    dsimp [k] at h
    omega
  have hr := ModularForm.rank_eq_one_add_rank_cuspForm hk he
  rw [ModularForm.dimension_level_one k he, if_neg hmod12] at hr
  have hc :
      Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = (k / 12 : ℕ) := by
    apply Cardinal.add_one_inj.mp
    calc
      Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) + 1 =
          1 + Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) := add_comm _ _
      _ = (↑(k / 12 + 1) : Cardinal) := hr.symm
      _ = (↑(k / 12) : Cardinal) + 1 := by simp
  change Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) ≤ 1 ↔ d ≤ 40
  rw [hc]
  change ((k / 12 : ℕ) : Cardinal) ≤ (↑(1 : ℕ) : Cardinal) ↔ d ≤ 40
  rw [Nat.cast_le]
  dsimp [k]
  omega
