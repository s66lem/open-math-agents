import OMAStatements.S_oeis_a173239
import Mathlib

open OMA.S_oeis_a173239

theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  classical
  intro k n hk
  have hkpos : 0 < k := hk
  have hrec (N : ℕ) (hN : k ≤ N) : numParts k N = p (N - k) + numParts k (N - k) := by
    let e := Nat.Partition.partitionWithPartEquiv hk hN
    unfold numParts
    calc
      _ = ∑ q : {q : Nat.Partition N // k ∈ q.parts}, q.val.parts.count k := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun q : Nat.Partition N => k ∈ q.parts))
          (fun q => by simp) (fun q => q.parts.count k), Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q _
        by_cases h : k ∈ q.parts
        · rw [if_pos h]
        · rw [if_neg h, Multiset.count_eq_zero_of_notMem h]
      _ = ∑ q : Nat.Partition (N - k), (q.parts.count k + 1) := by
        symm
        apply Fintype.sum_equiv e.symm
        intro q
        simp [e, Multiset.count_cons_self]
      _ = p (N - k) + ∑ q : Nat.Partition (N - k), q.parts.count k := by
        simp [p, Finset.sum_add_distrib, add_comm]
  symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hrec (n + k) (by omega), Nat.add_sub_cancel]
    by_cases hkn : k ≤ n
    · have hind := ih (n - k) (by omega)
      have hparts : numParts k n = rowSum k (n - k) := by
        simpa only [Nat.sub_add_cancel hkn] using hind
      have hd : (n - k) / k + 1 = n / k := by
        have h := Nat.add_div_of_dvd_left (a := n - k) (b := k) (dvd_refl k)
        simpa only [Nat.sub_add_cancel hkn, Nat.div_self hkpos] using h.symm
      rw [hparts]
      unfold rowSum
      rw [hd, Finset.sum_range_succ']
      simp only [T, mul_zero, Nat.sub_zero]
      rw [add_comm (p n)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.mul_succ, Nat.add_comm (k * j), ← Nat.sub_sub]
    · have hn : n < k := Nat.lt_of_not_ge hkn
      have hz : numParts k n = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        exact Multiset.count_eq_zero_of_notMem (fun h =>
          (not_le_of_gt hn) (Nat.Partition.le_of_mem_parts h))
      rw [hz]
      simp [rowSum, T, Nat.div_eq_of_lt hn]
