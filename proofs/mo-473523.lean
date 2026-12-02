import OMAStatements.S_mo_473523

open Set Metric


theorem OMA.solution : type_of% @OMA.S_mo_473523.main := by
  intro X _ _ _ _ H hH hzero hadd hmix
  have hcont (t : NNReal) : Continuous (fun x : X => H (x,t)) :=
    hH.comp (continuous_id.prodMk continuous_const)
  let z : ℕ → X := TopologicalSpace.denseSeq X
  have hz : DenseRange z := TopologicalSpace.denseRange_denseSeq X
  let radius (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hrad (m : ℕ) : 0 < radius m := by dsimp [radius]; positivity
  let W (p : ℕ × ℕ × ℕ) : Set X :=
    ⋃ r : {r : NNReal // (p.1 : NNReal) ≤ r},
      (fun x => H (x, r.val)) ⁻¹' ball (z p.2.1) (radius p.2.2)
  have hopen (p) : IsOpen (W p) :=
    isOpen_iUnion fun r => isOpen_ball.preimage (hcont r.val)
  have hdense (p) : Dense (W p) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨R, hR⟩ := hmix U hU hne (radius p.2.2) (hrad _)
    let r := max R (p.1 : NNReal)
    obtain ⟨x, hxU, hx⟩ := hR r (le_max_left _ _) (z p.2.1)
    refine ⟨x, hxU, mem_iUnion.mpr ⟨⟨r, le_max_right _ _⟩, ?_⟩⟩
    change dist (H (x, r)) (z p.2.1) < radius p.2.2
    rwa [dist_comm]
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  have htail (N : ℕ) : DenseRange (fun r : {r : NNReal // (N : NNReal) ≤ r} => H (x,r.val)) := by
    apply Metric.denseRange_iff.mpr
    intro y ε hε
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hz y (ε/2) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0:ℝ) < ε/2 by positivity)
    have hw : x ∈ W (N,j,m) := mem_iInter.mp hx _
    obtain ⟨r, hr⟩ := mem_iUnion.mp hw
    change dist (H (x,r.val)) (z j) < radius m at hr
    refine ⟨r, ?_⟩
    have ht := dist_triangle y (z j) (H (x,r.val))
    rw [dist_comm (z j) (H (x,r.val))] at ht
    change radius m < ε / 2 at hm
    linarith
  suffices hordered : ∀ s t : NNReal, s < t → H (x,t) ≠ H (x,s) by
    refine ⟨x, fun s t hne => ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact hordered s t h
    · exact (hordered t s h).symm
  intro s t hst heq
  let p := t - s
  have hp : 0 < p := tsub_pos_of_lt hst
  have hps : p+s=t := tsub_add_cancel_of_le hst.le
  obtain ⟨N, hN⟩ := exists_nat_gt s
  have heventual (r : {r : NNReal // (N : NNReal) ≤ r}) : H (H (x,r.val),p) = H (x,r.val) := by
    have hsr : s ≤ r.val := hN.le.trans r.property
    calc
      H (H (x,r.val),p) = H (x,p+r.val) := (hadd x r.val p).symm
      _ = H (x,(r.val-s)+t) := by
        rw [← hps, add_left_comm, tsub_add_cancel_of_le hsr]
      _ = H (H (x,t),r.val-s) := hadd x t (r.val-s)
      _ = H (H (x,s),r.val-s) := by rw [heq]
      _ = H (x,r.val) := by rw [← hadd, tsub_add_cancel_of_le hsr]
  let E : Set X := {y | H (y,p) = y}
  have hclosed : IsClosed E := isClosed_eq (hcont p) continuous_id
  have hrange : range (fun r : {r : NNReal // (N : NNReal) ≤ r} => H (x,r.val)) ⊆ E := by
    rintro _ ⟨r,rfl⟩
    exact heventual r
  have hfix (y : X) : H (y,p) = y :=
    hclosed.closure_subset_iff.mpr hrange (htail N y)
  have hmul (y : X) (k : ℕ) : H (y,(k : NNReal)*p) = y := by
    induction k with
    | zero => simpa using hzero y
    | succ k ih =>
      have he : ((k+1 : ℕ) : NNReal)*p = p+(k : NNReal)*p := by push_cast; ring
      rw [he, hadd, ih, hfix]
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  have hpos : 0 < dist a b := dist_pos.mpr hab
  let ε := dist a b / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R, hR⟩ := hmix (ball a ε) isOpen_ball (nonempty_ball.mpr hε) ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (R/p)
  have hRk : R ≤ (k : NNReal)*p := (div_le_iff₀ hp).mp hk.le
  obtain ⟨y, hy, hy'⟩ := hR _ hRk b
  rw [hmul] at hy'
  have ht := dist_triangle a y b
  rw [dist_comm a y, dist_comm y b] at ht
  change dist y a < ε at hy
  dsimp [ε] at hy hy'
  linarith
