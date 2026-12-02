import OMAStatements.S_mo_52952

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
open OMA.S_mo_52952

theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hb : Bornology.IsBounded (frontier Ω) :=
    hΩ.closure.subset frontier_subset_closure
  have hlim := tendsto_measure_thickening_of_isClosed
    (μ := volume) (s := frontier Ω)
    ⟨1, zero_lt_one, hb.thickening.measure_lt_top.ne⟩ isClosed_frontier
  exact ⟨fun h => h ▸ hlim, fun h => tendsto_nhds_unique hlim h⟩
