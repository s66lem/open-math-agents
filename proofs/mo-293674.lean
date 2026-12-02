import OMAStatements.S_mo_293674

open OMA.S_mo_293674 Finset Filter

private lemma pow_le_factorial_add (M r : ℕ) : M ^ r ≤ (M + r).factorial := by
  induction r with
  | zero => exact Nat.factorial_pos M
  | succ r ih =>
    rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (M + r + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma tail_count_bound {n k : ℕ} (hn : 0 < n) (_hk : 1 ≤ k) (hkn : k ≤ n) :
    k.factorial * (univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card ≤ n * n ^ n := by
  classical
  have hsub : univ.filter (fun f : Fin n → Fin n => k ≤ macc f) ⊆
      univ.biUnion fun j : Fin n =>
        ((univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
          univ.filter fun f : Fin n → Fin n => ∀ i ∈ S, f i = j := by
    intro f hf
    have hkm : k ≤ macc f := (mem_filter.mp hf).2
    have hne : (univ : Finset (Fin n)).Nonempty := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact univ_nonempty
    obtain ⟨j, _, hjmax⟩ := exists_mem_eq_sup univ hne (fiberSize f)
    have hkj : k ≤ fiberSize f j := by
      rw [macc] at hkm
      rw [← hjmax]
      exact hkm
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hkj
    refine mem_biUnion.mpr ⟨j, mem_univ j, mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hScard⟩, ?_⟩⟩
    refine mem_filter.mpr ⟨mem_univ f, fun i hi => ?_⟩
    exact (mem_filter.mp (hSsub hi)).2
  have hfiber_card : ∀ (j : Fin n) (S : Finset (Fin n)), S.card = k →
      (univ.filter fun f : Fin n → Fin n => ∀ i ∈ S, f i = j).card = n ^ (n - k) := by
    intro j S hScard
    let T : Finset (Fin n) := univ \ S
    have hTcard : T.card = n - k := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hScard]
    let Φ : (T → Fin n) → (Fin n → Fin n) :=
      fun g i => if h : i ∈ T then g ⟨i, h⟩ else j
    have hcard_eq : (univ.filter fun f : Fin n → Fin n => ∀ i ∈ S, f i = j).card =
        (univ : Finset (T → Fin n)).card := by
      refine Finset.card_bij (fun f _ x => f x.1) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro f₁ hf₁ f₂ hf₂ hEq
        funext i
        by_cases hi : i ∈ S
        · rw [(mem_filter.mp hf₁).2 i hi, (mem_filter.mp hf₂).2 i hi]
        · have hiT : i ∈ T := mem_sdiff.mpr ⟨mem_univ i, hi⟩
          exact congrFun hEq ⟨i, hiT⟩
      · intro g _
        refine ⟨Φ g, mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, ?_⟩
        · have hiT : i ∉ T := fun h => (mem_sdiff.mp h).2 hi
          simp [Φ, hiT]
        · funext x
          simp [Φ, x.2]
    rw [hcard_eq, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTcard]
  have hcard_le : (univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card ≤
      n * n.choose k * n ^ (n - k) := by
    calc (univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card
        ≤ (univ.biUnion fun j : Fin n =>
            ((univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
              univ.filter fun f : Fin n → Fin n => ∀ i ∈ S, f i = j).card := card_le_card hsub
      _ ≤ ∑ j : Fin n, (((univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
            univ.filter fun f : Fin n → Fin n => ∀ i ∈ S, f i = j).card := card_biUnion_le
      _ ≤ ∑ j : Fin n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
            (univ.filter fun f : Fin n → Fin n => ∀ i ∈ S, f i = j).card :=
            Finset.sum_le_sum fun j _ => card_biUnion_le
      _ = ∑ _j : Fin n, ∑ _S ∈ (univ : Finset (Fin n)).powersetCard k, n ^ (n - k) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S hS => ?_
            exact hfiber_card j S (mem_powersetCard.mp hS).2
      _ = n * n.choose k * n ^ (n - k) := by
            simp [card_powersetCard, mul_assoc]
  have hdesc : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  calc k.factorial * (univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card
      ≤ k.factorial * (n * n.choose k * n ^ (n - k)) := Nat.mul_le_mul_left _ hcard_le
    _ = n * (k.factorial * n.choose k) * n ^ (n - k) := by ring
    _ ≤ n * n ^ k * n ^ (n - k) := by
          gcongr
    _ = n * (n ^ k * n ^ (n - k)) := by ring
    _ = n * n ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]

private lemma expected_le_add_tail {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    expected n ≤ (k : ℝ) + (n : ℝ) ^ 2 / (k.factorial : ℝ) := by
  classical
  let bad : Finset (Fin n → Fin n) := univ.filter fun f => k ≤ macc f
  let good : Finset (Fin n → Fin n) := univ.filter fun f => ¬ k ≤ macc f
  have hsum_split : ∑ f : Fin n → Fin n, (macc f : ℝ) =
      (∑ f ∈ bad, (macc f : ℝ)) + (∑ f ∈ good, (macc f : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun f : Fin n → Fin n => k ≤ macc f)]
  have hbad_sum : ∑ f ∈ bad, (macc f : ℝ) ≤ (bad.card : ℝ) * (n : ℝ) := by
    calc ∑ f ∈ bad, (macc f : ℝ)
        ≤ ∑ _f ∈ bad, (n : ℝ) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hle : macc f ≤ n := Finset.sup_le fun j _ => by
            calc fiberSize f j ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
              _ = n := by simp
          exact_mod_cast hle
      _ = (bad.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hgood_sum : ∑ f ∈ good, (macc f : ℝ) ≤ ((n : ℝ) ^ n) * (k : ℝ) := by
    calc ∑ f ∈ good, (macc f : ℝ)
        ≤ ∑ _f ∈ good, (k : ℝ) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hlt : macc f < k := not_le.mp (mem_filter.mp hf).2
          exact_mod_cast hlt.le
      _ = (good.card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((univ : Finset (Fin n → Fin n)).card : ℝ) * (k : ℝ) := by
          have hcard : good.card ≤ (univ : Finset (Fin n → Fin n)).card :=
            card_filter_le _ _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg k)
      _ = ((n : ℝ) ^ n) * (k : ℝ) := by simp
  have htail : (bad.card : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ n / (k.factorial : ℝ) := by
    have hnat := tail_count_bound hn hk hkn
    have hreal : (k.factorial : ℝ) * (bad.card : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ n := by
      exact_mod_cast hnat
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (le_div_iff₀' hkf).mpr hreal
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  rw [expected, hsum_split]
  calc ((∑ f ∈ bad, (macc f : ℝ)) + (∑ f ∈ good, (macc f : ℝ))) / (n : ℝ) ^ n
      ≤ ((bad.card : ℝ) * (n : ℝ) + (n : ℝ) ^ n * (k : ℝ)) / (n : ℝ) ^ n := by
        gcongr
    _ = (k : ℝ) + (bad.card : ℝ) * (n : ℝ) / (n : ℝ) ^ n := by
        field_simp
        ring
    _ ≤ (k : ℝ) + ((n : ℝ) * (n : ℝ) ^ n / (k.factorial : ℝ)) * (n : ℝ) / (n : ℝ) ^ n := by
        gcongr
    _ = (k : ℝ) + (n : ℝ) ^ 2 / (k.factorial : ℝ) := by
        field_simp

theorem OMA.solution : type_of% @OMA.S_mo_293674.main := by
  rintro ⟨L, hL, htend⟩
  let ε : ℝ := min (L / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hL) (by norm_num)
  have hε_le_L : ε ≤ L / 2 := min_le_left _ _
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  let M : ℕ := ⌈Real.exp (16 / ε)⌉₊ + 1
  have hM_ge : Real.exp (16 / ε) ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (16 / ε))
    push_cast [M]
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Find N large enough via Metric.tendsto_atTop and Real.tendsto_log_atTop
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₁, hN₁⟩ := htend (L / 2) (half_pos hL)
  let B : ℝ := max (8 * ((M : ℝ) + 1) / ε) (8 / ε)
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp hlog_tend (max B 2)).exists_forall_of_atTop
  let n : ℕ := max (max N₁ N₂) 3
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_N₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn3 : 3 ≤ n := le_max_right _ _
  have hlog_ge : max B 2 ≤ Real.log (n : ℝ) := hN₂ n hn_N₂
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [le_max_right B 2]
  have hlog_ge_B : B ≤ Real.log (n : ℝ) := le_trans (le_max_left B 2) hlog_ge
  let k : ℕ := ⌊(ε / 2) * Real.log (n : ℝ)⌋₊
  have hk_le_real : (k : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hk_gt_real : (ε / 2) * Real.log (n : ℝ) - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((ε / 2) * Real.log (n : ℝ))
    linarith
  have hε_log_ge1 : 8 ≤ ε * Real.log (n : ℝ) := by
    have h1 : 8 / ε ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_ge_B
    simpa only [mul_comm] using (div_le_iff₀ hε_pos).mp h1
  have hε_log_geM : 8 * ((M : ℝ) + 1) ≤ ε * Real.log (n : ℝ) := by
    have h1 : 8 * ((M : ℝ) + 1) / ε ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_ge_B
    simpa only [mul_comm] using (div_le_iff₀ hε_pos).mp h1
  have hk_ge1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  have hk_le_n : k ≤ n := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_lt : Real.log (n : ℝ) < (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans_lt (by linarith)
    have h1 : (k : ℝ) ≤ (n : ℝ) := calc
      _ ≤ (ε / 2) * Real.log (n : ℝ) := hk_le_real
      _ ≤ 1 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
      _ ≤ _ := by simpa using hlog_lt.le
    exact_mod_cast h1
  have hM_le_k : M ≤ k := by
    have : (M : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  have hkm_ge : (ε / 8) * Real.log (n : ℝ) ≤ ((k - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM_le_k]
    linarith
  have hfact_ge : (n : ℝ) ^ 2 ≤ (k.factorial : ℝ) := by
    have hnat : M ^ (k - M) ≤ k.factorial := by
      have h := pow_le_factorial_add M (k - M)
      rwa [Nat.add_sub_of_le hM_le_k] at h
    have h1 : (M : ℝ) ^ (k - M) ≤ (k.factorial : ℝ) := by exact_mod_cast hnat
    have h2 : (n : ℝ) ^ 2 = Real.exp ((16 / ε) * ((ε / 8) * Real.log (n : ℝ))) := by
      have hexp : (16 / ε) * ((ε / 8) * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
        field_simp; ring
      rw [hexp, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h3 : Real.exp ((16 / ε) * ((ε / 8) * Real.log (n : ℝ))) ≤ (M : ℝ) ^ (k - M) := by
      calc Real.exp ((16 / ε) * ((ε / 8) * Real.log (n : ℝ)))
          ≤ Real.exp ((16 / ε) * ((k - M : ℕ) : ℝ)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left hkm_ge (by positivity)
        _ = (Real.exp (16 / ε)) ^ (k - M) := by
              rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (M : ℝ) ^ (k - M) := by
              exact pow_le_pow_left₀ (Real.exp_pos _).le hM_ge _
    linarith
  have hexp_le : expected n ≤ ε * Real.log (n : ℝ) := by
    have h1 := expected_le_add_tail (by omega : 0 < n) hk_ge1 hk_le_n
    have h2 : (n : ℝ) ^ 2 / (k.factorial : ℝ) ≤ 1 :=
      div_le_one_of_le₀ hfact_ge (by positivity)
    linarith
  have hratio_le : expected n / Real.log (n : ℝ) ≤ L / 2 := by
    have h1 : expected n / Real.log (n : ℝ) ≤ ε := (div_le_iff₀ hlog_pos).mpr hexp_le
    linarith
  have hdist := hN₁ n hn_N₁
  rw [Real.dist_eq, abs_lt] at hdist
  linarith
