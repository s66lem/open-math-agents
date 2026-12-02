import OMAStatements.S_mo_496439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hfin p hp q hq hlo hgt hdvd
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let S := NumberField.RingOfIntegers K
  haveI : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  haveI : q.IsPrime := hq
  let Q : P.primesOver S := ⟨q, hq, hlo⟩
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := S) P
  rw [NumberField.RingOfIntegers.rank K, hfin] at hsum
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun r : P.primesOver S => r.val.ramificationIdx ℤ * r.val.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  have he_le : q.ramificationIdx ℤ ≤ 4 :=
    (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos q ℤ)).trans hle
  have hp_le : p ≤ 4 := (Nat.le_of_dvd (by omega) hdvd).trans he_le
  have hp2 := hp.two_le
  have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  omega
