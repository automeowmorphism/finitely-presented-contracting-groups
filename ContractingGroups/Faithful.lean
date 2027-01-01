module

public import ContractingGroups.Action

/-!
# The action is faithful

A translation by `f` in the kernel has `f` divisible by every power of `t - 1`.
-/

public section

namespace ContractingGroups

open Grp

private noncomputable abbrev ker : Subgroup Grp := (MulAction.toPermHom Grp (List Letter)).ker

private lemma mem_ker {g : Grp} : g ∈ ker ↔ ∀ w : List Letter, g • w = w := by
  rw [MonoidHom.mem_ker, Equiv.ext_iff]; rfl

private lemma u_mul_mem {f : R} (h : tr f ∈ ker) (i j : ℤ) : tr (u i j * f) ∈ ker := by
  simpa [conj_tr] using (inferInstance : ker.Normal).conj_mem _ h (⟨0, i, j⟩ : Grp)

private lemma ev_eq_zero {f : R} (h : tr f ∈ ker) : ev f = 0 := by
  have := mem_ker.1 h [(0, 0, 0)]
  rw [smul_cons, List.cons.injEq] at this
  simpa [onLetter, tr] using congrArg Prod.fst this.1

private lemma κ_mem {f : R} (h : tr f ∈ ker) : tr (κ f) ∈ ker := by
  have hx : onLetter (tr f) (0, 0, 0) = (0, 0, 0) := by simp [onLetter, tr, ev_eq_zero h]
  have hs : sec (tr f) (0, 0, 0) = tr (κ f) := by
    have ha : arg (tr f) (0, 0, 0) = f := by rw [arg, hx]; simp [rep, u_zero, tr]
    rw [sec, ha]
    simp [tr, carry]
  rw [← hs]
  exact mem_ker.2 fun w ↦ (List.cons.inj (mem_ker.1 h ((0, 0, 0) :: w))).2

private lemma pow_dvd (n : ℕ) : ∀ f : R, tr f ∈ ker → (t - 1 : R) ^ n ∣ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, pow_one]; exact dvd_of_ev_eq_zero (ev_eq_zero hf)
    have hC (k : ℕ) : (t - 1 : R) ^ n ∣ coeffMap (t ^ k * ((t - 1) * f)) := by
      have h1 := ih _ (κ_mem (u_mul_mem hf (k + 2) 0))
      have h2 : κ (u (k + 2) 0 * f) = coeffMap (t ^ k * ((t - 1) * f)) := by
        have e : ((u (k + 2) 0 : Rˣ) : R) = t ^ k * t ^ 2 := by
          simp only [u, zpow_zero, mul_one]
          rw [← pow_add]; exact_mod_cast rfl
        have := Units.inv_mul t
        rw [κ, e]
        congr 1
        linear_combination ((t : R) - 1) * t ^ k * f * ((t⁻¹ : Rˣ) * t + 1) * this
      rwa [h2] at h1
    have h3 := decomp ((t - 1) * f)
    have hd (k : ℕ) := pow_dvd_pow_of_dvd (hC k) 3
    have h4 : ((t : R) - 1) ^ (n * 3) ∣ t ^ 2 * ((t - 1) * f) := by
      rw [h3, pow_mul]
      refine dvd_add (dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left ?_ _)) (hd 2)
      · simpa using hd 0
      · simpa using hd 1
    rw [← Units.val_pow_eq_pow_val, Units.dvd_mul_left] at h4
    have h5 : ((t : R) - 1) * (t - 1) ^ (n + 1) ∣ (t - 1) * f :=
      (pow_succ' ((t : R) - 1) (n + 1)) ▸ (pow_dvd_pow _ (by omega)).trans h4
    have h0 : (t : R) - 1 ≠ 0 := fun h ↦ by
      have := (eq_zero_of_u_eq_one (i := 1) (j := 0)
        (by simpa [u] using Units.ext (sub_eq_zero.1 h))).1
      omega
    exact (mul_dvd_mul_iff_left h0).1 h5

instance : FaithfulSMul Grp (List Letter) := by
  refine ⟨fun {g h} H ↦ ?_⟩
  have htr (f : R) (hf : tr f ∈ ker) : f = 0 :=
    eq_zero_of_forall_pow_dvd fun n ↦ pow_dvd n f hf
  have key (g : Grp) (hg : g ∈ ker) : g = 1 := by
    have h1 : tr (u g.i g.j - 1) ∈ ker := by
      have := ker.mul_mem hg ((inferInstance : ker.Normal).conj_mem _ (ker.inv_mem hg) (tr 1))
      rwa [show g * (tr 1 * g⁻¹ * (tr 1)⁻¹) = g * tr 1 * g⁻¹ * (tr 1)⁻¹ by group, conj_tr,
        tr_inv, tr_mul, mul_one, ← sub_eq_add_neg] at this
    obtain ⟨hi, hj⟩ := eq_zero_of_u_eq_one (Units.ext (sub_eq_zero.1 (htr _ h1)))
    have h2 : g = tr g.f := Grp.ext rfl hi hj
    rw [h2, htr g.f (h2 ▸ hg)]; rfl
  refine (inv_mul_eq_one.1 (key (h⁻¹ * g) (mem_ker.2 fun w ↦ ?_))).symm
  rw [mul_smul, H, inv_smul_smul]

end ContractingGroups
