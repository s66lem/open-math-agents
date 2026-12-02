import OMAStatements.S_mo_137906

open OMA.S_mo_137906
open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  intro T w h₀ hs k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hset : ((tail k : Submodule ℂ H) : Set H) =
        ⋂ i : Fin k, ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).ker : Set H) := by
      simp [tail]
    rw [hset]
    exact isClosed_iInter fun i =>
      isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).continuous
  · intro hbot
    let x : H := lp.single 2 k (1 : ℂ)
    have hx : x ∈ tail k := by
      simp only [tail, Submodule.mem_iInf, LinearMap.mem_ker]
      intro i
      change lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) i.val = 0
      exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) i.isLt.ne
    rw [hbot, Submodule.mem_bot] at hx
    have h1 : x k = 0 := by rw [hx]; rfl
    have h2 : x k = 1 := lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)
    exact one_ne_zero (h2.symm.trans h1)
  · intro htop
    let y : H := lp.single 2 0 (1 : ℂ)
    have hy : y ∈ tail k := by rw [htop]; trivial
    simp only [tail, Submodule.mem_iInf, LinearMap.mem_ker] at hy
    have h1 : y 0 = 0 := hy ⟨0, hk⟩
    have h2 : y 0 = 1 := lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)
    exact one_ne_zero (h2.symm.trans h1)
  · intro x hx
    simp only [tail, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro i
    change T x i.val = 0
    cases hi : i.val with
    | zero => exact h₀ x
    | succ n =>
      rw [hs x n]
      have hxn : x n = 0 := hx ⟨n, by omega⟩
      simp [hxn]
