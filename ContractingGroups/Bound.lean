module

public import ContractingGroups.Group

/-!
# The coefficient map lowers the size of an element

The size of `f` is the least `m` with `f = P / (t(t+1))ᵐ` and `deg P ≤ 3m`.
-/

open Polynomial

@[expose] public noncomputable section

namespace ContractingGroups

/-- The size of `f` is at most `m`: it is `P / (t(t+1))ᵐ` with `deg P ≤ 3m`. -/
def SizeLE (m : ℕ) (f : R) : Prop :=
  ∃ P : (ZMod 3)[X], P.natDegree ≤ 3 * m ∧ ι den ^ m * f = ι P

lemma natDegree_den_pow (k : ℕ) : (den ^ k).natDegree ≤ 2 * k := by
  have : den.natDegree ≤ 2 := by unfold den; compute_degree
  exact natDegree_pow_le.trans (by nlinarith)

namespace SizeLE

lemma mono {m n : ℕ} {f : R} (h : SizeLE m f) (hmn : m ≤ n) : SizeLE n f := by
  obtain ⟨P, hP, e⟩ := h
  refine ⟨den ^ (n - m) * P, ?_, ?_⟩
  · have := natDegree_den_pow (n - m)
    exact natDegree_mul_le.trans (by omega)
  · rw [map_mul, ← e, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]

lemma add {m : ℕ} {f g : R} (hf : SizeLE m f) (hg : SizeLE m g) : SizeLE m (f + g) := by
  obtain ⟨P, hP, e⟩ := hf
  obtain ⟨Q, hQ, e'⟩ := hg
  exact ⟨P + Q, natDegree_add_le_of_degree_le hP hQ, by rw [mul_add, e, e', map_add]⟩

lemma neg {m : ℕ} {f : R} (hf : SizeLE m f) : SizeLE m (-f) := by
  obtain ⟨P, hP, e⟩ := hf
  exact ⟨-P, by rwa [natDegree_neg], by rw [mul_neg, e, map_neg]⟩

lemma mul {m n : ℕ} {f g : R} (hf : SizeLE m f) (hg : SizeLE n g) : SizeLE (m + n) (f * g) := by
  obtain ⟨P, hP, e⟩ := hf
  obtain ⟨Q, hQ, e'⟩ := hg
  exact ⟨P * Q, natDegree_mul_le.trans (by omega), by rw [map_mul, ← e, ← e']; ring⟩

lemma const (c : ZMod 3) : SizeLE 0 (ι (C c)) := ⟨C c, by simp, by simp⟩

lemma pow {m : ℕ} {f : R} (hf : SizeLE m f) (n : ℕ) : SizeLE (m * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma zpow {v : Rˣ} (h : SizeLE 1 (v : R)) (h' : SizeLE 1 ((v⁻¹ : Rˣ) : R)) (i : ℤ) :
    SizeLE i.natAbs ((v ^ i : Rˣ) : R) := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · simpa using h.pow n
  · simpa using h'.pow n

lemma t : SizeLE 1 (t : R) :=
  ⟨den * X, by unfold den; compute_degree, by rw [map_mul, coe_t, pow_one]⟩

lemma t_inv : SizeLE 1 ((ContractingGroups.t⁻¹ : Rˣ) : R) :=
  ⟨X + 1, by compute_degree; omega, by
    rw [pow_one, ι_den, mul_right_comm, Units.mul_inv, one_mul, coe_s, coe_t, map_add, map_one]⟩

lemma s : SizeLE 1 (s : R) :=
  ⟨den * (X + 1), by unfold den; compute_degree, by
    rw [map_mul, coe_s, coe_t, pow_one, map_add, map_one]⟩

lemma s_inv : SizeLE 1 ((ContractingGroups.s⁻¹ : Rˣ) : R) :=
  ⟨X, by compute_degree; omega, by rw [pow_one, ι_den, mul_assoc, Units.mul_inv, mul_one, coe_t]⟩

lemma u (i j : ℤ) : SizeLE (i.natAbs + j.natAbs) (u i j : R) := by
  rw [ContractingGroups.u, Units.val_mul]
  exact (zpow t t_inv i).mul (zpow s s_inv j)

lemma coeffMap {m : ℕ} {f : R} (h : SizeLE m f) : SizeLE ((m + 2) / 3) (coeffMap f) := by
  obtain ⟨P, hP, e⟩ := h
  set q := (m + 2) / 3
  have hq : m ≤ 3 * q := by omega
  have e' : ι den ^ (3 * q) * f = ι (den ^ (3 * q - m) * P) := by
    rw [map_mul, ← e, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
  refine ⟨_, ?_, coeffMap_spec e'⟩
  refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
  rw [coeff_contract three_ne_zero]
  refine coeff_eq_zero_of_natDegree_lt ?_
  have := natDegree_den_pow (3 * q - m)
  have := natDegree_mul_le (p := den ^ (3 * q - m)) (q := P)
  omega

end SizeLE

lemma exists_sizeLE (f : R) : ∃ m, SizeLE m f := by
  obtain ⟨n, P, h⟩ := exists_num f
  refine ⟨n + P.natDegree, den ^ P.natDegree * P, ?_, by rw [map_mul, ← h, map_pow]; ring⟩
  have := natDegree_den_pow P.natDegree
  exact natDegree_mul_le.trans (by omega)

lemma finite_setOf_sizeLE (m : ℕ) : {f | SizeLE m f}.Finite := by
  obtain ⟨v, hv⟩ := isUnit_den.pow m
  refine (Set.finite_range fun c : Fin (3 * m + 1) → ZMod 3 ↦
    (↑v⁻¹ : R) * ι (∑ i : Fin (3 * m + 1), monomial (i : ℕ) (c i))).subset ?_
  rintro f ⟨P, hP, e⟩
  refine ⟨fun i ↦ P.coeff i, ?_⟩
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ monomial i (P.coeff i)),
    ← as_sum_range' P _ (by omega), ← e, ← hv, Units.inv_mul_cancel_left]

end ContractingGroups
