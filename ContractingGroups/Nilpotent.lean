module

public import ContractingGroups.Group
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index

/-!
# The group is not virtually nilpotent

A subgroup of finite index contains a power of `t` and a non-zero translation,
and their iterated commutators are never trivial.
-/

public section

namespace ContractingGroups

open Grp
open scoped commutatorElement

theorem not_isVirtuallyNilpotent : ¬ Group.IsVirtuallyNilpotent Grp := by
  rintro ⟨N, hN, hfin⟩
  obtain ⟨m, hm, -, hT⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero
    (⟨0, 1, 0⟩ : Grp)
  obtain ⟨a, b, hab, hq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (tr ((t : R) ^ n) : Grp ⧸ N))
  have hv : ∀ n : ℤ, t ^ n = 1 → n = 0 := fun n h ↦
    (eq_zero_of_u_eq_one (i := n) (j := 0) (by simpa [u] using h)).1
  obtain ⟨y, hy, hyN⟩ : ∃ y : R, y ≠ 0 ∧ tr y ∈ N := by
    refine ⟨-(t : R) ^ a + (t : R) ^ b, fun h ↦ hab ?_, ?_⟩
    · have h1 : t ^ a = t ^ b := Units.ext (by push_cast; linear_combination -h)
      have := hv (a - b) (by rw [zpow_sub, zpow_natCast, zpow_natCast, h1, mul_inv_cancel])
      omega
    · rw [← tr_mul, ← tr_inv]
      exact QuotientGroup.eq.1 hq
  set T : Grp := ⟨0, 1, 0⟩ ^ m
  have hi : T.i = m := by simp [T, i_pow]
  have hj : T.j = 0 := by simp [T, j_pow]
  have hz : ((t ^ m : Rˣ) : R) - 1 ≠ 0 := fun h ↦ hm.ne' (by
    exact_mod_cast hv m (Units.ext (by simpa using sub_eq_zero.1 h)))
  have key : ∀ n, ∃ x : R, x ≠ 0 ∧ tr x ∈ N.lowerCentralSeries n := by
    intro n
    induction n with
    | zero => exact ⟨y, hy, hyN⟩
    | succ n ih =>
      obtain ⟨x, hx, hxn⟩ := ih
      refine ⟨(((t ^ m : Rˣ) : R) - 1) * x, mul_ne_zero hz hx, ?_⟩
      have := inv_mem (Subgroup.commutator_mem_commutator hxn hT)
      rw [commutatorElement_inv, commutatorElement_def, conj_tr, hi, hj, tr_inv, tr_mul] at this
      have hu : u m 0 = t ^ m := by rw [u, zpow_natCast, zpow_zero, mul_one]
      rwa [hu, ← sub_eq_add_neg, ← sub_one_mul] at this
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries N).1 hN
  obtain ⟨x, hx, hxn⟩ := key n
  rw [hn, Subgroup.mem_bot] at hxn
  exact hx (congrArg Grp.f hxn)

end ContractingGroups
