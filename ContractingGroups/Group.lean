module

public import ContractingGroups.Ring
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The group `𝔽₃[t, 1/t, 1/(t+1)] ⋊ ℤ²`
-/

open Polynomial

@[expose] public noncomputable section

namespace ContractingGroups

/-- The unit `tⁱ (t+1)ʲ`. -/
def u (i j : ℤ) : Rˣ := t ^ i * s ^ j

lemma u_zero : u 0 0 = 1 := by simp [u]

lemma u_add (i j k l : ℤ) : u (i + k) (j + l) = u i j * u k l := by
  simp only [u, zpow_add]; exact mul_mul_mul_comm _ _ _ _

lemma u_neg (i j : ℤ) : u (-i) (-j) = (u i j)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← u_add, neg_add_cancel, neg_add_cancel, u_zero]

lemma pow_eq_pow_of_eval {a b c d : ℕ} {F H : (ZMod 3)[X]} {z : ZMod 3} (hF : F.eval z = 0)
    (hH : H.eval z ≠ 0) (h : F ^ a * H ^ b = F ^ c * H ^ d) (hac : a = 0 ∨ c = 0) :
    a = 0 ∧ c = 0 := by
  have := congrArg (eval z) h
  simp only [eval_mul, eval_pow, hF] at this
  rcases hac with rfl | rfl
  · refine ⟨rfl, by_contra fun hc ↦ pow_ne_zero b hH ?_⟩
    rwa [pow_zero, one_mul, zero_pow hc, zero_mul] at this
  · refine ⟨by_contra fun hc ↦ pow_ne_zero d hH ?_, rfl⟩
    rw [pow_zero, one_mul, zero_pow hc, zero_mul] at this
    exact this.symm

lemma eq_zero_of_u_eq_one {i j : ℤ} (h : u i j = 1) : i = 0 ∧ j = 0 := by
  have key : X ^ i.toNat * (X + 1 : (ZMod 3)[X]) ^ j.toNat
      = X ^ (-i).toNat * (X + 1) ^ (-j).toNat := by
    apply ι_injective
    have h1 : t ^ (i.toNat : ℤ) * s ^ (j.toNat : ℤ)
        = t ^ ((-i).toNat : ℤ) * s ^ ((-j).toNat : ℤ) := by
      have e : u i.toNat j.toNat = u i j * u (-i).toNat (-j).toNat := by
        rw [← u_add]; congr 1 <;> omega
      rwa [h, one_mul] at e
    have h2 := congrArg (Units.val) h1
    simp only [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val] at h2
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    exact h2
  have h1 := pow_eq_pow_of_eval (z := 0) (by simp) (by simp) key (by omega)
  have h2 := pow_eq_pow_of_eval (a := j.toNat) (c := (-j).toNat) (z := -1) (F := X + 1) (H := X) (by simp) (by simp)
    (by rw [mul_comm, key, mul_comm]) (by omega)
  omega

/-- The group `R ⋊ ℤ²`, where `(i, j)` acts on `R` as multiplication by `tⁱ (t+1)ʲ`. -/
@[ext] structure Grp where
  /-- The translation part. -/
  f : R
  /-- The exponent of `t`. -/
  i : ℤ
  /-- The exponent of `t + 1`. -/
  j : ℤ

namespace Grp

instance : Mul Grp := ⟨fun g h ↦ ⟨g.f + u g.i g.j * h.f, g.i + h.i, g.j + h.j⟩⟩

instance : One Grp := ⟨⟨0, 0, 0⟩⟩

instance : Inv Grp := ⟨fun g ↦ ⟨-(u (-g.i) (-g.j) * g.f), -g.i, -g.j⟩⟩

lemma mul_def (g h : Grp) : g * h = ⟨g.f + u g.i g.j * h.f, g.i + h.i, g.j + h.j⟩ := rfl

lemma one_def : (1 : Grp) = ⟨0, 0, 0⟩ := rfl

lemma inv_def (g : Grp) : g⁻¹ = ⟨-(u (-g.i) (-g.j) * g.f), -g.i, -g.j⟩ := rfl

instance : Group Grp := Group.ofLeftAxioms
  (fun g h k ↦ by
    ext
    · simp only [mul_def, u_add, Units.val_mul]; ring
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _)
  (fun g ↦ by simp [mul_def, one_def, u_zero])
  (fun g ↦ by simp [mul_def, one_def, inv_def])

/-- The translation by `f`. -/
def tr (f : R) : Grp := ⟨f, 0, 0⟩

lemma tr_mul (f g : R) : tr f * tr g = tr (f + g) := by simp [tr, mul_def, u_zero]

lemma tr_inv (f : R) : (tr f)⁻¹ = tr (-f) := by simp [tr, inv_def, u_zero]

lemma tr_pow (f : R) (n : ℕ) : tr f ^ n = tr (n • f) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; rfl
  | succ n ih => rw [pow_succ, ih, tr_mul, succ_nsmul]

lemma conj_tr (g : Grp) (f : R) : g * tr f * g⁻¹ = tr (u g.i g.j * f) := by
  rw [mul_inv_eq_iff_eq_mul]
  simp [tr, mul_def, u_zero, add_comm]

lemma i_pow (g : Grp) (n : ℕ) : (g ^ n).i = n * g.i := by
  induction n with
  | zero => rw [pow_zero, one_def]; simp
  | succ n ih => rw [pow_succ, mul_def, ih]; push_cast; ring

lemma j_pow (g : Grp) (n : ℕ) : (g ^ n).j = n * g.j := by
  induction n with
  | zero => rw [pow_zero, one_def]; simp
  | succ n ih => rw [pow_succ, mul_def, ih]; push_cast; ring

lemma T_zpow (k : ℤ) : (⟨0, 1, 0⟩ : Grp) ^ k = ⟨0, k, 0⟩ := by
  let τ : Multiplicative ℤ →* Grp :=
    { toFun k := ⟨0, k.toAdd, 0⟩
      map_one' := rfl
      map_mul' k l := by simp [mul_def] }
  exact ((map_zpow τ (.ofAdd 1) k).symm.trans (by rw [← ofAdd_zsmul, zsmul_one]))

lemma U_zpow (k : ℤ) : (⟨0, 0, 1⟩ : Grp) ^ k = ⟨0, 0, k⟩ := by
  let τ : Multiplicative ℤ →* Grp :=
    { toFun k := ⟨0, 0, k.toAdd⟩
      map_one' := rfl
      map_mul' k l := by simp [mul_def] }
  exact ((map_zpow τ (.ofAdd 1) k).symm.trans (by rw [← ofAdd_zsmul, zsmul_one]))

end Grp

end ContractingGroups
