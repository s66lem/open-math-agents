import OMAStatements.S_mo_255410
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  intro n b s hconv hsymm h
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) <
      volume s := by
    simpa using h
  have h_fund := ZSpan.isAddFundamentalDomain' b volume
  haveI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨⟨x, hx⟩, hnz, hs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    h_fund hsymm hconv hvol
  exact ⟨x, hx, fun h0 => hnz (Subtype.ext h0), hs⟩
