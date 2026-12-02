import OMAStatements.S_oeis_a156284
import Mathlib

open OMA.S_oeis_a156284 in
theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq
  have core (p q : ℕ) (hp : p ∈ A156284) (hq : q ∈ A156284)
      (hle : q ≤ p) (h : p+q = 2^k) : False := by
    obtain ⟨pp, po, ps⟩ := hp
    obtain ⟨qp, qo, qs⟩ := hq
    have hk : 3 ≤ k := by
      have hp3 : 3 ≤ p := by have := pp.two_le; obtain ⟨a,ha⟩ := po; omega
      have hq3 : 3 ≤ q := by have := qp.two_le; obtain ⟨a,ha⟩ := qo; omega
      by_contra hh
      interval_cases k <;> norm_num at h <;> omega
    have hd : 2^k = 2 * 2^(k-1) := by
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ']
    have hne : p ≠ 2^(k-1) := by
      obtain ⟨a,ha⟩ := po
      rw [show k-1 = (k-2)+1 by omega, pow_succ']
      omega
    have hq2 := qp.two_le
    rw [Survives] at ps
    have H := ps k hk (by omega) (by omega)
    rw [show 2^k-p = q by omega] at H
    exact H ⟨qp, qs⟩
  intro h
  rcases le_total q p with he | he
  · exact core p q hp hq he h
  · exact core q p hq hp he (by simpa [add_comm] using h)
