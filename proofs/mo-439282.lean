import OMAStatements.S_mo_439282

theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ hδ N a b
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ i : ℕ,
        δ (n.choose i • ((⇑δ)^[i] a * (⇑δ)^[n - i] b)) =
          n.choose i • ((⇑δ)^[i + 1] a * (⇑δ)^[n - i] b) +
            n.choose i • ((⇑δ)^[i] a * (⇑δ)^[n - i + 1] b) := by
      intro i
      rw [map_nsmul, hδ, smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsplit1 :
        ∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑δ)^[i + 1] a * (⇑δ)^[n - i] b) =
          (∑ i ∈ Finset.range n, n.choose i • ((⇑δ)^[i + 1] a * (⇑δ)^[n - i] b)) +
            n.choose n • ((⇑δ)^[n + 1] a * (⇑δ)^[0] b) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    have hsplit2 :
        ∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑δ)^[i] a * (⇑δ)^[n - i + 1] b) =
          (∑ i ∈ Finset.range n, n.choose (i + 1) • ((⇑δ)^[i + 1] a * (⇑δ)^[n - (i + 1) + 1] b)) +
            n.choose 0 • ((⇑δ)^[0] a * (⇑δ)^[n + 1] b) := by
      rw [Finset.sum_range_succ', Nat.sub_zero]
    rw [hsplit1, hsplit2]
    have hmid :
        (∑ i ∈ Finset.range n, n.choose i • ((⇑δ)^[i + 1] a * (⇑δ)^[n - i] b)) +
          (∑ i ∈ Finset.range n,
            n.choose (i + 1) • ((⇑δ)^[i + 1] a * (⇑δ)^[n - (i + 1) + 1] b)) =
        ∑ i ∈ Finset.range n,
          (n + 1).choose (i + 1) • ((⇑δ)^[i + 1] a * (⇑δ)^[n - i] b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hsub : n - (i + 1) + 1 = n - i := by omega
      rw [hsub, ← add_nsmul, Nat.choose_succ_succ, add_comm (n.choose i)]
    have hrhs :
        ∑ i ∈ Finset.range n,
          (n + 1).choose (i + 1) • ((⇑δ)^[i + 1] a * (⇑δ)^[n + 1 - (i + 1)] b) =
        ∑ i ∈ Finset.range n,
          (n + 1).choose (i + 1) • ((⇑δ)^[i + 1] a * (⇑δ)^[n - i] b) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.succ_sub_succ]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    rw [hrhs, ← hmid]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero]
    abel
