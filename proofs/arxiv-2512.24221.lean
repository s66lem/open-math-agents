import OMAStatements.S_arxiv_2512_24221

open OMA.S_arxiv_2512_24221

private theorem nimCopies_parity (n g : ℕ) :
    nimCopies n g = if n % 2 = 0 then 0 else g := by
  induction n with
  | zero => simp [nimCopies]
  | succ n ih =>
      rw [nimCopies, ih]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have hs : (n + 1) % 2 = 1 := by omega
        simp [hn, hs]
      · have hs : (n + 1) % 2 = 0 := by omega
        simp [hn, hs]

private theorem star_parity (n : ℕ) (h : 0 < n) :
    starValue n = if n % 2 = 0 then 2 else 1 := by
  cases n with
  | zero => omega
  | succ n =>
      rw [starValue, nimCopies_parity]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have hs : (n + 1) % 2 = 1 := by omega
        simp [hn, hs, mex]
      · have hs : (n + 1) % 2 = 0 := by omega
        simp [hn, hs, mex]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main := by
  refine ⟨star_parity, ?_⟩
  intro n m hn hm
  have hstep (j : ℕ) : (j * m) % 2 = (j % 2) * (m % 2) := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      rcases Nat.mod_two_eq_zero_or_one m with hk | hk <;> simp [hj, hk]
  rcases Nat.mod_two_eq_zero_or_one m with he | he
  · have hprev : (m - 1) % 2 = 1 := by omega
    induction n with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => norm_num [treeValue, nimCopies_parity, star_parity _ hm, hprev, he, mex]
        | succ n =>
            have hi := ih (Nat.succ_pos n)
            simp only [he, if_true] at hi
            rw [treeValue, hi, nimCopies_parity, nimCopies_parity, nimCopies_parity, hstep]
            rcases Nat.mod_two_eq_zero_or_one (n + 1) with hj | hj <;>
              simp [he, hprev, hj, mex, star_parity _ hm]
  · have hprev : (m - 1) % 2 = 0 := by omega
    induction n with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => norm_num [treeValue, nimCopies_parity, star_parity _ hm, hprev, he, mex]
        | succ n =>
            have hi := ih (Nat.succ_pos n)
            rcases Nat.mod_two_eq_zero_or_one (n + 1) with hj | hj
            · have hk : (n + 1 + 1) % 2 = 1 := by omega
              simp [he, hj] at hi
              rw [treeValue, hi, nimCopies_parity, nimCopies_parity, nimCopies_parity, hstep]
              simp [he, hprev, hj, hk, mex, star_parity _ hm]
            · have hk : (n + 1 + 1) % 2 = 0 := by omega
              simp [he, hj] at hi
              rw [treeValue, hi, nimCopies_parity, nimCopies_parity, nimCopies_parity, hstep]
              simp [he, hprev, hj, hk, mex, star_parity _ hm]
