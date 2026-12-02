import OMAStatements.S_mo_311969
import Mathlib

private abbrev QCircle : Set (AddCircle (1 : ℝ)) :=
  {x : AddCircle (1 : ℝ) | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))}

private lemma qcircle_countable : QCircle.Countable := by
  have h : QCircle = Set.range (fun q : ℚ => (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))) := by
    ext x
    simp [QCircle, eq_comm]
  rw [h]
  exact Set.countable_range _

theorem OMA.solution : type_of% @OMA.S_mo_311969.main := by
  have hcount : Countable QCircle := Set.countable_coe_iff.mpr qcircle_countable
  refine ⟨?_, ?_, ?_⟩
  · constructor
    intro s _ hs x hx y hy
    by_contra hxy
    have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    have himg_conn : IsConnected ((fun z : QCircle => dist x z) '' s) :=
      ⟨⟨0, x, hx, dist_self x⟩, hs.image (fun z : QCircle => dist x z)
        (continuous_const.dist continuous_id).continuousOn⟩
    have h0 : (0 : ℝ) ∈ (fun z : QCircle => dist x z) '' s := ⟨x, hx, dist_self x⟩
    have hd : dist x y ∈ (fun z : QCircle => dist x z) '' s := ⟨y, hy, rfl⟩
    have hIcc : Set.Icc (0 : ℝ) (dist x y) ⊆ (fun z : QCircle => dist x z) '' s :=
      himg_conn.Icc_subset h0 hd
    have hcnt : ((fun z : QCircle => dist x z) '' s).Countable :=
      (Set.to_countable s).image _
    have hIoo : (Set.Ioo (0 : ℝ) (dist x y)).Countable :=
      (hcnt.mono hIcc).mono Set.Ioo_subset_Icc_self
    have hle : Cardinal.mk (Set.Ioo (0 : ℝ) (dist x y)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hIoo
    rw [Cardinal.mk_Ioo_real hdist_pos] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  · intro hdisc
    have h0mem : (0 : AddCircle (1 : ℝ)) ∈ QCircle := ⟨0, by simp⟩
    let z0 : QCircle := ⟨0, h0mem⟩
    have hopen : IsOpen ({z0} : Set QCircle) := isOpen_discrete {z0}
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUopen, hUeq⟩ := hopen
    have h0U : (0 : AddCircle (1 : ℝ)) ∈ U := by
      have : z0 ∈ Subtype.val ⁻¹' U := by rw [hUeq]; exact Set.mem_singleton z0
      exact this
    have hcont : Continuous (fun r : ℝ => (QuotientAddGroup.mk r : AddCircle (1 : ℝ))) :=
      continuous_quotient_mk'
    have hpre : IsOpen ((fun r : ℝ => (QuotientAddGroup.mk r : AddCircle (1 : ℝ))) ⁻¹' U) :=
      hUopen.preimage hcont
    have h0pre : (0 : ℝ) ∈ (fun r : ℝ => (QuotientAddGroup.mk r : AddCircle (1 : ℝ))) ⁻¹' U := by
      simpa using h0U
    rw [Metric.isOpen_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre 0 h0pre
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ε) 1)
    have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hinv_lt : (1 : ℝ) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hnpos]
      have : 1 / ε < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      rwa [div_lt_iff₀ hε, mul_comm] at this
    have hmemU : (QuotientAddGroup.mk ((1 / (n : ℝ)) : ℝ) : AddCircle (1 : ℝ)) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hnpos)]
      exact hinv_lt
    have hmemQ : (QuotientAddGroup.mk ((1 / (n : ℝ)) : ℝ) : AddCircle (1 : ℝ)) ∈ QCircle :=
      ⟨(1 : ℚ) / (n : ℚ), by push_cast; rfl⟩
    have hpt : (⟨QuotientAddGroup.mk ((1 / (n : ℝ)) : ℝ), hmemQ⟩ : QCircle) ∈ ({z0} : Set QCircle) := by
      rw [← hUeq]
      exact hmemU
    have heq : (QuotientAddGroup.mk ((1 / (n : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      congr_arg Subtype.val (Set.mem_singleton_iff.mp hpt)
    rw [QuotientAddGroup.eq_zero_iff] at heq
    rcases heq with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by rw [hk]; exact div_pos one_pos hnpos
    have hk1 : (k : ℝ) < 1 := by
      rw [hk, div_lt_one hnpos]; exact hn1
    have hkZ0 : 0 < k := by exact_mod_cast hk0
    have hkZ1 : k < 1 := by exact_mod_cast hk1
    omega
  · intro hcomp
    have hcompSet : IsCompact QCircle := isCompact_iff_compactSpace.mpr hcomp
    have hclosed : IsClosed QCircle := hcompSet.isClosed
    have hdense : Dense QCircle := by
      intro x
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [mem_closure_iff]
      intro U hU hrU
      have hcont : Continuous (fun t : ℝ => (QuotientAddGroup.mk t : AddCircle (1 : ℝ))) :=
        continuous_quotient_mk'
      have hpre : IsOpen ((fun t : ℝ => (QuotientAddGroup.mk t : AddCircle (1 : ℝ))) ⁻¹' U) :=
        hU.preimage hcont
      rw [Metric.isOpen_iff] at hpre
      obtain ⟨ε, hε, hball⟩ := hpre r hrU
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + ε by linarith)
      refine ⟨QuotientAddGroup.mk (q : ℝ), hball ?_, ⟨q, rfl⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have huniv : QCircle = Set.univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    have hsqrt : (QuotientAddGroup.mk (Real.sqrt 2) : AddCircle (1 : ℝ)) ∈ QCircle := by
      rw [huniv]; trivial
    rcases hsqrt with ⟨q, hq⟩
    have hdiff : (QuotientAddGroup.mk (Real.sqrt 2 - (q : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hq, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at hdiff
    rcases hdiff with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hrat : Real.sqrt 2 = ((q + k : ℚ) : ℝ) := by push_cast; linarith
    exact irrational_sqrt_two ⟨q + k, hrat.symm⟩
