import OMAStatements.S_mo_364714

private lemma exists_nonorth (e : Fin 3 → OMA.S_mo_364714.Vec)
    (he : ∀ i, dotProduct (e i) (e i) = 1) :
    ∃ t : ℕ, ∀ i : Fin 3,
      dotProduct (e i) ![1, (t : ℝ), ((t : ℝ) ^ 2)] ≠ 0 := by
  let bad : Fin 3 → Finset ℕ := fun i =>
    (Finset.range 7).filter (fun t : ℕ => dotProduct (e i) ![1, (t : ℝ), ((t : ℝ) ^ 2)] = 0)
  have hbad_card : ∀ i : Fin 3, (bad i).card ≤ 2 := by
    intro i
    by_contra hgt
    have h3 : 3 ≤ (bad i).card := by omega
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
    have ha : dotProduct (e i) ![1, (a : ℝ), ((a : ℝ) ^ 2)] = 0 :=
      (Finset.mem_filter.mp (hs (by simp))).2
    have hb : dotProduct (e i) ![1, (b : ℝ), ((b : ℝ) ^ 2)] = 0 :=
      (Finset.mem_filter.mp (hs (by simp))).2
    have hc : dotProduct (e i) ![1, (c : ℝ), ((c : ℝ) ^ 2)] = 0 :=
      (Finset.mem_filter.mp (hs (by simp))).2
    have hei := he i
    have heval (t : ℕ) : dotProduct (e i) ![1, (t : ℝ), ((t : ℝ) ^ 2)] =
        e i 0 + e i 1 * (t : ℝ) + e i 2 * (t : ℝ) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons] <;> ring
    rw [heval] at ha hb hc
    simp only [dotProduct, Fin.sum_univ_three] at hei
    have habR : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hab
    have hacR : (a : ℝ) ≠ (c : ℝ) := by exact_mod_cast hac
    have hbcR : (b : ℝ) ≠ (c : ℝ) := by exact_mod_cast hbc
    have h1 : ((b : ℝ) - (a : ℝ)) * (e i 1 + e i 2 * ((b : ℝ) + (a : ℝ))) = 0 := by
      linear_combination hb - ha
    have h2 : ((c : ℝ) - (a : ℝ)) * (e i 1 + e i 2 * ((c : ℝ) + (a : ℝ))) = 0 := by
      linear_combination hc - ha
    have h1' : e i 1 + e i 2 * ((b : ℝ) + (a : ℝ)) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr habR.symm)
    have h2' : e i 1 + e i 2 * ((c : ℝ) + (a : ℝ)) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hacR.symm)
    have h3' : e i 2 * ((c : ℝ) - (b : ℝ)) = 0 := by linear_combination h2' - h1'
    have he2 : e i 2 = 0 := (mul_eq_zero.mp h3').resolve_right (sub_ne_zero.mpr hbcR.symm)
    have he1 : e i 1 = 0 := by simpa [he2] using h1'
    have he0 : e i 0 = 0 := by simpa [he1, he2] using ha
    simp [he0, he1, he2] at hei
  have hunion : (Finset.univ.biUnion bad).card ≤ 6 := by
    calc
      (Finset.univ.biUnion bad).card ≤ ∑ i : Fin 3, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum (fun i _ => hbad_card i)
      _ = 6 := by decide
  have hlt : (Finset.univ.biUnion bad).card < (Finset.range 7).card := by
    rw [Finset.card_range]; omega
  obtain ⟨t, ht, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, fun i hi => hnot ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨ht, hi⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  obtain ⟨t, ht⟩ := exists_nonorth e he
  let v : OMA.S_mo_364714.Vec := ![1, (t : ℝ), ((t : ℝ) ^ 2)]
  have hvpos : 0 < dotProduct v v := by
    simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
    positivity
  let s : ℝ := Real.sqrt (dotProduct v v)
  have hspos : 0 < s := Real.sqrt_pos.mpr hvpos
  have hsne : s ≠ 0 := ne_of_gt hspos
  let u : OMA.S_mo_364714.Vec := s⁻¹ • v
  have huu : dotProduct u u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : s * s = dotProduct v v := Real.mul_self_sqrt (le_of_lt hvpos)
    field_simp [hsne]
    linarith
  have heu : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    simp only [u, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hsne) (ht i)
  refine ⟨fun _ => 0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro heq
    have hu_eq : u = -u := congr_arg (fun p => p.2.1) heq
    have hu0 : u = 0 := by
      funext j
      change u j = (0 : ℝ)
      have hj := congr_fun hu_eq j
      simp only [Pi.neg_apply] at hj
      linarith
    rw [hu0, dotProduct_zero] at huu
    norm_num at huu
  · refine ⟨by simp, huu, fun i => ⟨heu i, by simp⟩⟩
  · refine ⟨by simp, ?_, fun i => ⟨?_, by simp⟩⟩
    · simp [huu]
    · simp [heu i]
