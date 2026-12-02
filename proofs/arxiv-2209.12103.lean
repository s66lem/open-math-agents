import OMAStatements.S_arxiv_2209_12103

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12103.main := by
  intro p hp hp3
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    have hp2 : p = 2 := by omega
    exact (by norm_num [hp2] : ¬ p ∣ 3) hdvd
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨hclique, hcard⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 : (OMA.S_arxiv_2209_12103.cubicCayley p).Adj u v :=
      hclique (by simp) (by simp) huv
    have h2 : (OMA.S_arxiv_2209_12103.cubicCayley p).Adj v w :=
      hclique (by simp) (by simp) hvw
    have h3 : (OMA.S_arxiv_2209_12103.cubicCayley p).Adj w u :=
      hclique (by simp) (by simp) huw.symm
    rcases h1 with ⟨x, hx, hxy⟩
    rcases h2 with ⟨y, hy, hyz⟩
    rcases h3 with ⟨z, hz, hzx⟩
    have hsum1 : x + y + z = 0 := by
      have h := congrArg Prod.fst (by
        calc (x, x ^ 3) + (y, y ^ 3) + (z, z ^ 3)
            = (v - u) + (w - v) + (u - w) := by rw [hxy, hyz, hzx]
          _ = 0 := by abel)
      simpa using h
    have hsum3 : x ^ 3 + y ^ 3 + z ^ 3 = 0 := by
      have h := congrArg Prod.snd (by
        calc (x, x ^ 3) + (y, y ^ 3) + (z, z ^ 3)
            = (v - u) + (w - v) + (u - w) := by rw [hxy, hyz, hzx]
          _ = 0 := by abel)
      simpa using h
    have hprod : (3 : ZMod p) * x * y * z = 0 := by
      linear_combination hsum3 - (x + y + z) ^ 2 * hsum1 +
        3 * (x * y + y * z + z * x) * hsum1
    have hxyz : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
    have hmul : (3 : ZMod p) * (x * y * z) = 0 := by linear_combination hprod
    exact (mul_eq_zero.mp hmul).elim h3ne hxyz
  · intro u v huv
    let a : ZMod p := (v - u).1
    let b : ZMod p := (v - u).2
    by_cases ha : a = 0
    · have hempty : {w : ZMod p × ZMod p |
          (OMA.S_arxiv_2209_12103.cubicCayley p).Adj u w ∧
            (OMA.S_arxiv_2209_12103.cubicCayley p).Adj v w} = ∅ := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨x, _, hxu⟩ ⟨y, _, hyv⟩
        have hxy : x - y = 0 := by
          have := congrArg Prod.fst (by
            calc (x, x ^ 3) - (y, y ^ 3) = (w - u) - (w - v) := by rw [hxu, hyv]
              _ = v - u := by abel)
          simpa [a, ha] using this
        have hxeq : x = y := sub_eq_zero.mp hxy
        have hvu : v - u = 0 := by
          calc v - u = (w - u) - (w - v) := by abel
            _ = (x, x ^ 3) - (y, y ^ 3) := by rw [hxu, hyv]
            _ = 0 := by rw [hxeq, sub_self]
        exact huv (sub_eq_zero.mp hvu).symm
      rw [hempty, Set.ncard_empty]
      omega
    · let P : Polynomial (ZMod p) :=
        Polynomial.C (3 * a) * Polynomial.X ^ 2 - Polynomial.C (3 * a ^ 2) * Polynomial.X +
          Polynomial.C (a ^ 3 - b)
      have hPne : P ≠ 0 := by
        intro h0
        have hc2 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 2) h0
        have hc : P.coeff 2 = 3 * a := by
          dsimp [P]
          rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          simp
        exact (mul_ne_zero h3ne ha) (by simpa only [hc, Polynomial.coeff_zero] using hc2)
      have hdeg : P.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hcard_roots : (P.roots.toFinset : Set (ZMod p)).ncard ≤ 2 := by
        rw [Set.ncard_coe_finset]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
      refine le_trans ?_ hcard_roots
      refine Set.ncard_le_ncard_of_injOn (fun w => (w - u).1) ?_ ?_ (Set.toFinite _)
      · rintro w ⟨⟨x, _, hxu⟩, ⟨y, _, hyv⟩⟩
        have hwfst : (w - u).1 = x := by rw [hxu]
        rw [hwfst, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
          Polynomial.IsRoot.def]
        have hsub : (x, x ^ 3) - (y, y ^ 3) = v - u := by
          calc (x, x ^ 3) - (y, y ^ 3) = (w - u) - (w - v) := by rw [hxu, hyv]
            _ = v - u := by abel
        have h1 : x - y = a := congrArg Prod.fst hsub
        have h2 : x ^ 3 - y ^ 3 = b := congrArg Prod.snd hsub
        have hy : y = x - a := by linear_combination -h1
        simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hy] at h2
        linear_combination h2
      · rintro w₁ ⟨⟨x₁, _, hx₁⟩, _⟩ w₂ ⟨⟨x₂, _, hx₂⟩, _⟩ heq
        have h12 : x₁ = x₂ := by simpa [hx₁, hx₂] using heq
        have hdiff : w₁ - u = w₂ - u := by rw [hx₁, hx₂, h12]
        exact sub_left_inj.mp hdiff
  · intro u
    let S : Set (ZMod p) := {x : ZMod p | x ≠ 0}
    have hS : S.ncard = p - 1 := by
      have hcompl : S = ({0} : Set (ZMod p))ᶜ := by ext x; simp [S]
      rw [hcompl, Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod]
    rw [← hS]
    refine Set.ncard_congr (fun w _ => (w - u).1) ?_ ?_ ?_
    · rintro w ⟨x, hx, hwu⟩
      simpa [S, hwu] using hx
    · rintro w₁ w₂ ⟨x₁, _, hw₁⟩ ⟨x₂, _, hw₂⟩ heq
      have h12 : x₁ = x₂ := by simpa [hw₁, hw₂] using heq
      exact sub_left_inj.mp (by rw [hw₁, hw₂, h12])
    · intro x hx
      refine ⟨u + (x, x ^ 3), ⟨x, hx, by abel⟩, by simp⟩
