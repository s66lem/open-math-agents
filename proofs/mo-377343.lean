import OMAStatements.S_mo_377343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hsum
  classical
  have hmax (a : Fin n → ℚ)
      (h : (∑ i, a i*x i) = ∑ i ∈ Finset.univ.filter (fun i => 0 < a i), a i) :
      (∀ i, 0 < a i → x i = 1) ∧ ∀ i, a i < 0 → x i = 0 := by
    let d := fun i => (if 0 < a i then a i else 0) - a i*x i
    have hdn (i : Fin n) : 0 ≤ d i := by
      dsimp [d]
      rcases hx i with hi | hi <;> rw [hi] <;> split <;> linarith
    have hs : ∑ i, d i = 0 := by
      dsimp [d]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, h, sub_self]
    have hd := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hdn i).mp hs
    constructor <;> intro i hi <;> have hh := hd i (Finset.mem_univ i)
    · rcases hx i with hh' | hh'
      · simp [d,hi,hh'] at hh
        linarith
      · exact hh'
    · rcases hx i with hh' | hh'
      · exact hh'
      · simp [d,not_lt.mpr hi.le,hh'] at hh
        linarith
  refine ⟨fun h => hmax c (hsum.trans h), ?_, ?_, ?_⟩
  · intro h
    have hn := hmax (fun i => -c i) (by simpa [neg_pos, neg_mul, Finset.sum_neg_distrib, hsum, h])
    exact ⟨fun i hi => hn.1 i (by linarith [hi]), fun i hi => hn.2 i (by linarith [hi])⟩
  · intro hr hc i hi
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hc j) (by rcases hx j with h | h <;> simp [h])).mp (hsum.trans hr)
    exact (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'
  · intro hr hc i hi
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun j => -(c j*x j)) fun j _ =>
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hc j) (by rcases hx j with h | h <;> simp [h]))).mp
      (by rw [Finset.sum_neg_distrib, hsum, hr, neg_zero])
    exact (mul_eq_zero.mp (neg_eq_zero.mp (h i (Finset.mem_univ i)))).resolve_left hi.ne
