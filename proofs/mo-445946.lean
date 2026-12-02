import OMAStatements.S_mo_445946

open Function Set OMA.S_mo_445946

private lemma ball_expand_step {X : Type*} [MetricSpace X] {f : X → X} {lam δ₀ : ℝ}
    (hlam : 1 < lam)
    (hexp : ∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y))
    (hcov : ∀ x : X, closure (Metric.ball (f x) δ₀) ⊆ interior (f '' Metric.ball x δ₀))
    (x : X) {r : ℝ} (hr_le : r ≤ δ₀) :
    Metric.ball (f x) (min (lam * r) δ₀) ⊆ f '' Metric.ball x r := by
  intro y hy
  simp only [Metric.mem_ball, lt_min_iff] at hy
  have hy_in : y ∈ f '' Metric.ball x δ₀ :=
    interior_subset (hcov x (subset_closure (Metric.mem_ball.2 hy.2)))
  rcases hy_in with ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  rw [Metric.mem_ball] at hz ⊢
  have hdist := hexp z x (le_of_lt hz)
  have hpos : 0 < lam := by linarith
  have : lam * dist z x < lam * r := lt_of_le_of_lt hdist hy.1
  exact lt_of_mul_lt_mul_left this (le_of_lt hpos)

private lemma ball_expand_iter {X : Type*} [MetricSpace X] {f : X → X} {lam δ₀ : ℝ}
    (hlam : 1 < lam)
    (hexp : ∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y))
    (hcov : ∀ x : X, closure (Metric.ball (f x) δ₀) ⊆ interior (f '' Metric.ball x δ₀)) :
    ∀ (k : ℕ) (x : X) (r : ℝ), 0 < r → r ≤ δ₀ →
      Metric.ball ((f^[k]) x) (min (lam ^ k * r) δ₀) ⊆ (f^[k]) '' Metric.ball x r
  | 0, x, r, _, hr_le => by
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Set.image_id, min_eq_left hr_le]
    exact subset_rfl
  | k + 1, x, r, hr_pos, hr_le => by
    have hih := ball_expand_iter hlam hexp hcov k x r hr_pos hr_le
    have hstep := ball_expand_step hlam hexp hcov ((f^[k]) x) (min_le_right (lam ^ k * r) δ₀)
    have hmin_eq : min (lam * min (lam ^ k * r) δ₀) δ₀ = min (lam ^ (k + 1) * r) δ₀ := by
      have hlam_pos : 0 < lam := by linarith
      rw [mul_min_of_nonneg _ _ (le_of_lt hlam_pos), min_assoc]
      have hmin_r : min (lam * δ₀) δ₀ = δ₀ := min_eq_right (by nlinarith [hr_pos, hr_le])
      rw [hmin_r, pow_succ', mul_assoc]
    rw [Function.iterate_succ_apply', Function.iterate_succ', Set.image_comp, ← hmin_eq]
    exact hstep.trans (Set.image_mono hih)

theorem OMA.solution : type_of% @OMA.S_mo_445946.main := by
  intro X _ _ f _ ⟨lam, δ₀, hlam, hδ₀, hexp, hcov⟩
  constructor
  · intro hmix U hU_open hU_ne
    rcases hU_ne with ⟨x₀, hx₀⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hU_open x₀ hx₀
    let r : ℝ := min r₀ δ₀
    have hr_pos : 0 < r := lt_min hr₀_pos hδ₀
    have hr_le : r ≤ δ₀ := min_le_right _ _
    have hr_sub : Metric.ball x₀ r ⊆ U :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ₀ / r) hlam
    have hk_mul : δ₀ ≤ lam ^ k * r := by
      have := (div_lt_iff₀ hr_pos).1 hk
      linarith
    have hball_k : Metric.ball ((f^[k]) x₀) δ₀ ⊆ (f^[k]) '' U := by
      have h1 := ball_expand_iter hlam hexp hcov k x₀ r hr_pos hr_le
      rw [min_eq_right hk_mul] at h1
      exact h1.trans (Set.image_mono hr_sub)
    let w₀ : X := (f^[k]) x₀
    have hcover : (Set.univ : Set X) ⊆ ⋃ c : X, Metric.ball c (δ₀ / 2) := fun y _ =>
      Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (by linarith)⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun c : X => Metric.ball c (δ₀ / 2))
      (fun _ => Metric.isOpen_ball) hcover
    have hmix_i : ∀ c : X, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ((f^[m]) '' Metric.ball w₀ (δ₀ / 2) ∩ Metric.ball c (δ₀ / 2)).Nonempty := fun c =>
      hmix (Metric.ball w₀ (δ₀ / 2)) (Metric.ball c (δ₀ / 2)) Metric.isOpen_ball
        ⟨w₀, Metric.mem_ball_self (by linarith)⟩ Metric.isOpen_ball
        ⟨c, Metric.mem_ball_self (by linarith)⟩
    choose N hN using hmix_i
    obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 : ℝ) hlam
    let m : ℕ := max m₀ (F.sup N)
    have hm_pow : δ₀ ≤ lam ^ m * (δ₀ / 2) := by
      have hm_ge : m₀ ≤ m := le_max_left _ _
      have hpow_ge : 2 ≤ lam ^ m :=
        le_trans (le_of_lt hm₀) (pow_le_pow_right₀ (le_of_lt hlam) hm_ge)
      nlinarith
    refine ⟨m + k, Set.eq_univ_iff_forall.2 fun y => ?_⟩
    have hy_mem : y ∈ ⋃ c ∈ F, Metric.ball c (δ₀ / 2) := hF (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy_mem
    rcases hy_mem with ⟨c, hcF, hyc⟩
    have hm_ge_N : N c ≤ m := le_trans (Finset.le_sup hcF) (le_max_right _ _)
    rcases hN c m hm_ge_N with ⟨_, ⟨z, hz, rfl⟩, hfzc⟩
    have hy_in_ball : y ∈ Metric.ball ((f^[m]) z) δ₀ := by
      rw [Metric.mem_ball] at hyc hfzc ⊢
      calc dist y ((f^[m]) z)
          ≤ dist y c + dist c ((f^[m]) z) := dist_triangle y c ((f^[m]) z)
        _ = dist y c + dist ((f^[m]) z) c := by rw [dist_comm c ((f^[m]) z)]
        _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hyc hfzc
        _ = δ₀ := by ring
    have hball_z : Metric.ball z (δ₀ / 2) ⊆ Metric.ball w₀ δ₀ := by
      intro p hp
      rw [Metric.mem_ball] at hz hp ⊢
      calc dist p w₀ ≤ dist p z + dist z w₀ := dist_triangle p z w₀
        _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hp hz
        _ = δ₀ := by ring
    have hexp_z : Metric.ball ((f^[m]) z) δ₀ ⊆ (f^[m]) '' Metric.ball z (δ₀ / 2) := by
      have h1 := ball_expand_iter hlam hexp hcov m z (δ₀ / 2) (by linarith) (by linarith)
      rwa [min_eq_right hm_pow] at h1
    have hy_img : y ∈ (f^[m]) '' ((f^[k]) '' U) :=
      (hexp_z.trans ((Set.image_mono hball_z).trans (Set.image_mono hball_k))) hy_in_ball
    simpa [Function.iterate_add, Set.image_comp] using hy_img
  · intro hexact U V hU_open hU_ne _ hV_ne
    obtain ⟨n₀, hn₀⟩ := hexact U hU_open hU_ne
    have hsurj : Function.Surjective f := by
      by_cases hsub : Subsingleton X
      · intro y
        rcases hU_ne with ⟨x₀, _⟩
        exact ⟨x₀, Subsingleton.elim _ _⟩
      · rw [not_subsingleton_iff_nontrivial] at hsub
        rcases hsub with ⟨a, b, hab⟩
        obtain ⟨r, hr_pos, hr_ne⟩ : ∃ r : ℝ, 0 < r ∧ b ∉ Metric.ball a r :=
          ⟨dist a b, dist_pos.2 hab, by simp [dist_comm]⟩
        obtain ⟨m, hm⟩ := hexact (Metric.ball a r) Metric.isOpen_ball ⟨a, Metric.mem_ball_self hr_pos⟩
        cases m with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Set.image_id] at hm
          exact (hr_ne (hm ▸ Set.mem_univ b)).elim
        | succ m' =>
          intro y
          have hy : y ∈ (f^[m' + 1]) '' Metric.ball a r := hm ▸ Set.mem_univ y
          rw [Function.iterate_succ', Set.image_comp] at hy
          rcases hy with ⟨z, _, rfl⟩
          exact ⟨z, rfl⟩
    refine ⟨n₀, fun n hn => ?_⟩
    have hiter_surj : Function.Surjective (f^[n - n₀]) := hsurj.iterate (n - n₀)
    have himg : (f^[n]) '' U = Set.univ := by
      have hadd : n = (n - n₀) + n₀ := by omega
      rw [hadd, Function.iterate_add, Set.image_comp, hn₀, Set.image_univ_of_surjective hiter_surj]
    rw [himg, Set.univ_inter]
    exact hV_ne
