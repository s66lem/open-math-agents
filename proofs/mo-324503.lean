import OMAStatements.S_mo_324503

open OMA.S_mo_324503

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n hn1 hn6
  have icc11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc13 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc14 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc15 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc16 : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc22 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc23 : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc24 : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc25 : Finset.Icc 2 5 = ({2, 3, 4, 5} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc26 : Finset.Icc 2 6 = ({2, 3, 4, 5, 6} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc33 : Finset.Icc 3 3 = ({3} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc34 : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc35 : Finset.Icc 3 5 = ({3, 4, 5} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc36 : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc44 : Finset.Icc 4 4 = ({4} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc45 : Finset.Icc 4 5 = ({4, 5} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc46 : Finset.Icc 4 6 = ({4, 5, 6} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc55 : Finset.Icc 5 5 = ({5} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc56 : Finset.Icc 5 6 = ({5, 6} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  have icc66 : Finset.Icc 6 6 = ({6} : Finset ℕ) := by
    ext x
    simp [Finset.mem_Icc] <;> omega
  interval_cases n <;> norm_num [SPP, TSPP, TSSCPP2, icc11, icc12, icc13, icc14, icc15, icc16, icc22, icc23, icc24, icc25, icc26, icc33, icc34, icc35, icc36, icc44, icc45, icc46, icc55, icc56, icc66]
