import OMAStatements.S_arxiv_1905_02246
import Mathlib

open OMA.S_arxiv_1905_02246

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hcentral σ hnontrivial hratio
  have moved (x : L) (hx : σ x ≠ x) : ι x ∈ Subring.center D := by
    have hx0 : x ≠ 0 := by
      intro he
      exact hx (by simp [he])
    have hx1 : x + 1 ≠ 0 := by
      intro he
      have he' : x = -1 := by linear_combination he
      exact hx (by simp [he'])
    let c := x⁻¹ * σ x
    let d := (x + 1)⁻¹ * σ (x + 1)
    have hc : ι c ∈ Subring.center D := hratio x hx0
    have hd : ι d ∈ Subring.center D := hratio (x + 1) hx1
    have hc' : x * c = σ x := by simp [c, ← mul_assoc, hx0]
    have hd' : (x + 1) * d = σ x + 1 := by simp [d, ← mul_assoc, hx1]
    have hcd : x * (c - d) = d - 1 := by linear_combination hc' - hd'
    have hne : c - d ≠ 0 := by
      intro he
      have he' := sub_eq_zero.mp he
      have hd1 : d = 1 := sub_eq_zero.mp (by simpa only [he, mul_zero] using hcd.symm)
      exact hx (by simpa [he', hd1] using hc'.symm)
    have hleft : ι x * ι (c - d) = ι (d - 1) := by rw [← map_mul, hcd]
    have hcsub : ι (c - d) ∈ Subring.center D := by
      rw [map_sub]
      exact (Subring.center D).sub_mem hc hd
    have hdsub : ι (d - 1) ∈ Subring.center D := by
      rw [map_sub, map_one]
      exact (Subring.center D).sub_mem hd (Subring.center D).one_mem
    apply Subring.mem_center_iff.mpr
    intro z
    apply mul_right_cancel₀ ((map_ne_zero ι).mpr hne)
    calc
      (z * ι x) * ι (c - d) = z * ι (d - 1) := by rw [mul_assoc, hleft]
      _ = ι (d - 1) * z := Subring.mem_center_iff.mp hdsub z
      _ = ι x * (ι (c - d) * z) := by rw [← mul_assoc, hleft]
      _ = (ι x * z) * ι (c - d) := by
        rw [mul_assoc, Subring.mem_center_iff.mp hcsub z]
  obtain ⟨x, hx⟩ := hnontrivial
  have hall (y : L) : ι y ∈ Subring.center D := by
    by_cases hy : σ y = y
    · have hxy : σ (x + y) ≠ x + y := by
        intro he
        exact hx (add_right_cancel (by simpa only [map_add, hy] using he))
      simpa using (Subring.center D).sub_mem (moved (x + y) hxy) (moved x hx)
    · exact moved y hy
  intro a b
  obtain ⟨y, rfl⟩ := hcentral b (fun t => Subring.mem_center_iff.mp (hall t) b)
  exact Subring.mem_center_iff.mp (hall y) a
