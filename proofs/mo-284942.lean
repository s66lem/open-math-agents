import OMAStatements.S_mo_284942

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ hloc
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  have hMprime : M.IsPrime := hM.isPrime
  have hjac : IsJacobsonRing (Localization.AtPrime M) := hloc M
  let f : A →+* Localization.AtPrime M := algebraMap A (Localization.AtPrime M)
  have hdisjP : Disjoint (M.primeCompl : Set A) (P : Set A) := by
    rw [Set.disjoint_left]
    intro x hxM hxP
    exact hxM (hPM hxP)
  have hP'prime : (Ideal.map f P).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) P hP hdisjP
  have hP'jac : (Ideal.map f P).jacobson = Ideal.map f P :=
    isJacobsonRing_iff_prime_eq.mp hjac (Ideal.map f P) hP'prime
  have hmax_eq : (Ideal.map f P).jacobson = IsLocalRing.maximalIdeal (Localization.AtPrime M) := by
    apply le_antisymm
    · exact sInf_le ⟨IsLocalRing.le_maximalIdeal hP'prime.ne_top,
        IsLocalRing.maximalIdeal.isMaximal _⟩
    · apply le_sInf
      rintro Q ⟨_, hQmax⟩
      rw [IsLocalRing.eq_maximalIdeal hQmax]
  have hmapM : Ideal.map f M = IsLocalRing.maximalIdeal (Localization.AtPrime M) :=
    Localization.AtPrime.map_eq_maximalIdeal (I := M)
  have hmap_eq : Ideal.map f P = Ideal.map f M := by
    rw [← hP'jac, hmax_eq, hmapM]
  have hPM_eq : P = M := by
    have h1 := IsLocalization.comap_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) hP hdisjP
    have hdisjM : Disjoint (M.primeCompl : Set A) (M : Set A) := by
      rw [Set.disjoint_left]
      intro x hxM hx
      exact hxM hx
    have h2 := IsLocalization.comap_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) hMprime hdisjM
    rw [← h1, hmap_eq, h2]
  rw [hPM_eq]
  exact le_antisymm (sInf_le ⟨le_rfl, hM⟩) Ideal.le_jacobson
