import OMAStatements.S_mo_355222
import Mathlib

open Filter Topology

private lemma tendsto_of_monotoneOn_bdd {A : Set ℕ} (hA : A.Infinite) {N : ℕ}
    {g : ℕ → ℝ} (hmono : MonotoneOn g (A ∩ Set.Ici N))
    (hb : ∃ C : ℝ, ∀ n : ℕ, |g n| ≤ C) :
    ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  rcases hb with ⟨C, hC⟩
  let S : Set ℕ := A ∩ Set.Ici N
  have hSne : S.Nonempty := by
    obtain ⟨n, hnA, hnN⟩ := hA.exists_gt N
    exact ⟨n, hnA, le_of_lt hnN⟩
  have hBdd : BddAbove (g '' S) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact (abs_le.mp (hC n)).2
  let l : ℝ := sSup (g '' S)
  refine ⟨l, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨y, ⟨n₀, hn₀S, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hSne.image g) (sub_lt_self l hε)
  have hmem : Set.Ici (max N n₀) ∩ A ∈ atTop ⊓ 𝓟 A :=
    Filter.inter_mem_inf (Filter.Ici_mem_atTop (max N n₀)) (Filter.mem_principal_self A)
  refine Filter.mem_of_superset hmem ?_
  rintro n ⟨hn_ge, hnA⟩
  have hnS : n ∈ S := ⟨hnA, le_trans (le_max_left N n₀) hn_ge⟩
  have h1 : g n₀ ≤ g n := hmono hn₀S hnS (le_trans (le_max_right N n₀) hn_ge)
  have h2 : g n ≤ l := le_csSup hBdd ⟨n, hnS, rfl⟩
  change dist (g n) l < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma exists_mono_or_anti_subseq (u : ℕ → ℝ) :
    ∃ A : Set ℕ, A.Infinite ∧
      ∃ N : ℕ, MonotoneOn u (A ∩ Set.Ici N) ∨ AntitoneOn u (A ∩ Set.Ici N) := by
  let P : Set ℕ := {n : ℕ | ∀ m : ℕ, n ≤ m → u m ≤ u n}
  by_cases hP : P.Infinite
  · refine ⟨P, hP, 0, Or.inr ?_⟩
    intro a ha b hb hab
    exact ha.1 b hab
  · have hPfin : P.Finite := Set.not_infinite.mp hP
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∉ P := by
      rcases hPfin.bddAbove with ⟨M, hM⟩
      refine ⟨M + 1, fun n hn hnP => ?_⟩
      have := hM hnP
      omega
    have hnext : ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n < m ∧ u n < u m := by
      intro n hn
      have hnP : n ∉ P := hN n hn
      simp only [P, Set.mem_setOf_eq, not_forall, not_le] at hnP
      rcases hnP with ⟨m, hnm, hum⟩
      have hlt : n < m := lt_of_le_of_ne hnm fun heq => by subst heq; exact lt_irrefl _ hum
      exact ⟨m, hlt, hum⟩
    have hstep : ∀ p : {n : ℕ // N ≤ n}, {m : {n : ℕ // N ≤ n} // p.1 < m.1 ∧ u p.1 < u m.1} := by
      intro p
      let m := Classical.choose (hnext p.1 p.2)
      have hm := Classical.choose_spec (hnext p.1 p.2)
      exact ⟨⟨m, le_trans p.2 (le_of_lt hm.1)⟩, hm.1, hm.2⟩
    let seq : ℕ → {n : ℕ // N ≤ n} := Nat.rec ⟨N, le_rfl⟩ (fun _ p => (hstep p).1)
    have hseq_strict : StrictMono (fun k => (seq k).1) :=
      strictMono_nat_of_lt_succ fun k => (hstep (seq k)).2.1
    have hu_strict : StrictMono (fun k => u (seq k).1) :=
      strictMono_nat_of_lt_succ fun k => (hstep (seq k)).2.2
    refine ⟨Set.range (fun k => (seq k).1), Set.infinite_range_of_injective hseq_strict.injective,
      0, Or.inl ?_⟩
    rintro _ ⟨⟨k₁, rfl⟩, _⟩ _ ⟨⟨k₂, rfl⟩, _⟩ hle
    exact hu_strict.monotone (hseq_strict.le_iff_le.mp hle)

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hb
    rcases hM f with ⟨A, hA, hmono⟩
    refine ⟨A, hA, fun α => ?_⟩
    rcases hmono α with ⟨N, hma | hma⟩
    · exact tendsto_of_monotoneOn_bdd hA hma (hb α)
    · have hmono_neg : MonotoneOn (fun n => -f n α) (A ∩ Set.Ici N) := by
        intro a ha b hb' hab
        exact neg_le_neg (hma ha hb' hab)
      have hb_neg : ∃ C : ℝ, ∀ n : ℕ, |-f n α| ≤ C := by
        rcases hb α with ⟨C, hC⟩
        exact ⟨C, fun n => by simpa [abs_neg] using hC n⟩
      rcases tendsto_of_monotoneOn_bdd hA hmono_neg hb_neg with ⟨l, hl⟩
      refine ⟨-l, ?_⟩
      simpa using hl.neg
  · intro h
    have hMUnit : OMA.S_mo_355222.M Unit := by
      intro f
      rcases exists_mono_or_anti_subseq (fun n => f n ()) with ⟨A, hA, N, hma⟩
      exact ⟨A, hA, fun _ => ⟨N, hma⟩⟩
    have hBW : OMA.S_mo_355222.BWGloss Unit := h Unit hMUnit
    let f : ℕ → Unit → ℝ := fun n _ => (n : ℝ)
    have hf : ∀ n : ℕ, ∃ C : ℝ, ∀ α : Unit, |f n α| ≤ C := by
      intro n
      refine ⟨(n : ℝ), fun _ => ?_⟩
      simp [f]
    rcases hBW f hf with ⟨A, hA, hconv⟩
    rcases hconv () with ⟨l, hl⟩
    have hmem : {n : ℕ | (n : ℝ) < l + 1} ∈ atTop ⊓ 𝓟 A :=
      hl (Iio_mem_nhds (lt_add_one l))
    rw [Filter.mem_inf_principal] at hmem
    change ∀ᶠ n in atTop, n ∈ A → (n : ℝ) < l + 1 at hmem
    rw [Filter.eventually_atTop] at hmem
    rcases hmem with ⟨N, hN⟩
    obtain ⟨n, hnA, hngt⟩ := hA.exists_gt (max N (Nat.ceil (l + 1) + 1))
    have hlt : (n : ℝ) < l + 1 := hN n (le_trans (le_max_left _ _) (le_of_lt hngt)) hnA
    have hge : l + 1 ≤ (n : ℝ) := by
      have h1 : Nat.ceil (l + 1) ≤ n := by
        have := le_trans (le_max_right N (Nat.ceil (l + 1) + 1)) (le_of_lt hngt)
        omega
      exact le_trans (Nat.le_ceil (l + 1)) (by exact_mod_cast h1)
    linarith
