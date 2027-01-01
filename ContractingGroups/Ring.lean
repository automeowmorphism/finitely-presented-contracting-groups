module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.Submodule

/-!
# The ring `𝔽₃[t, 1/t, 1/(t+1)]` and its coefficient map
-/

open Polynomial

@[expose] public noncomputable section

namespace ContractingGroups

/-- The polynomial `t(t+1)`, which becomes invertible. -/
def den : (ZMod 3)[X] := X * (X + 1)

/-- The ring `𝔽₃[t, 1/t, 1/(t+1)]`. -/
abbrev R := Localization.Away den

/-- The map from polynomials to `R`. -/
abbrev ι : (ZMod 3)[X] →+* R := algebraMap _ _

lemma den_ne_zero : den ≠ 0 := mul_ne_zero X_ne_zero (X_add_C_ne_zero (1 : ZMod 3))

lemma ι_injective : Function.Injective ι :=
  IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors den_ne_zero)

instance : IsDomain R := IsLocalization.Away.isDomain (x := den) R den_ne_zero

lemma isUnit_den : IsUnit (ι den) := IsLocalization.Away.algebraMap_isUnit den

lemma ι_den_eq : ι den = ι X * ι (X + 1) := map_mul ι X (X + 1)

/-- The unit `t`. -/
def t : Rˣ := (isUnit_of_mul_isUnit_left (ι_den_eq ▸ isUnit_den)).unit

/-- The unit `t + 1`. -/
def s : Rˣ := (isUnit_of_mul_isUnit_right (ι_den_eq ▸ isUnit_den)).unit

lemma coe_t : (t : R) = ι X := rfl

lemma coe_s : (s : R) = t + 1 := (map_add ι X 1).trans (by rw [map_one, coe_t])

lemma ι_den : ι den = t * s := ι_den_eq

/-- Every element of `R` is a polynomial over a power of `t(t+1)`. -/
lemma exists_num (f : R) : ∃ (n : ℕ) (P : (ZMod 3)[X]), ι den ^ n * f = ι P := by
  obtain ⟨n, P, h⟩ := IsLocalization.Away.surj den f
  exact ⟨n, P, by rw [← h, mul_comm]⟩

lemma den_pow_mul_cancel {n : ℕ} {f g : R} (h : ι den ^ n * f = ι den ^ n * g) : f = g :=
  (isUnit_den.pow n).mul_left_cancel h

/-- `(P³ · Q)₀ = P · Q₀`, where `Q₀` collects the coefficients at multiples of 3. -/
lemma contract_cube_mul (P Q : (ZMod 3)[X]) : contract 3 (P ^ 3 * Q) = P * contract 3 Q := by
  rw [← ZMod.expand_card, mul_comm, contract_mul_expand three_ne_zero, mul_comm]

lemma exists_coeffMap (f : R) :
    ∃ y : R, ∀ (n : ℕ) (P : (ZMod 3)[X]), ι den ^ (3 * n) * f = ι P →
      ι den ^ n * y = ι (contract 3 P) := by
  obtain ⟨m, Q, hQ⟩ := exists_num f
  obtain ⟨v, hv⟩ := isUnit_den.pow m
  have hQ' : ι den ^ (3 * m) * f = ι (den ^ (2 * m) * Q) := by
    rw [map_mul, map_pow, ← hQ]; ring
  refine ⟨↑v⁻¹ * ι (contract 3 (den ^ (2 * m) * Q)), fun n P hP ↦ ?_⟩
  refine (isUnit_den.pow m).mul_left_cancel ?_
  have key : (den ^ m) ^ 3 * P = (den ^ n) ^ 3 * (den ^ (2 * m) * Q) := by
    apply ι_injective
    rw [map_mul, map_mul, ← hP, ← hQ', map_pow, map_pow, map_pow, map_pow]; ring
  have := congrArg (fun p ↦ ι (contract 3 p)) key
  simp only [contract_cube_mul, map_mul, map_pow] at this
  rw [this, mul_left_comm, ← hv, Units.mul_inv_cancel_left]

/-- The map `C` with `C(f₀³ + t f₁³ + t² f₂³) = f₀`. -/
def coeffMap (f : R) : R := (exists_coeffMap f).choose

lemma coeffMap_spec {f : R} {n : ℕ} {P : (ZMod 3)[X]} (h : ι den ^ (3 * n) * f = ι P) :
    ι den ^ n * coeffMap f = ι (contract 3 P) :=
  (exists_coeffMap f).choose_spec n P h

lemma exists_num_three (f : R) : ∃ (n : ℕ) (P : (ZMod 3)[X]), ι den ^ (3 * n) * f = ι P := by
  obtain ⟨n, P, h⟩ := exists_num f
  exact ⟨n, den ^ (2 * n) * P, by rw [map_mul, ← h, map_pow]; ring⟩

lemma coeffMap_add (f g : R) : coeffMap (f + g) = coeffMap f + coeffMap g := by
  obtain ⟨n, P, hP⟩ := exists_num_three f
  obtain ⟨m, Q, hQ⟩ := exists_num_three g
  have h1 : ι den ^ (3 * (n + m)) * f = ι ((den ^ m) ^ 3 * P) := by
    rw [map_mul, ← hP]; simp only [map_pow]; ring
  have h2 : ι den ^ (3 * (n + m)) * g = ι ((den ^ n) ^ 3 * Q) := by
    rw [map_mul, ← hQ]; simp only [map_pow]; ring
  refine den_pow_mul_cancel (n := n + m) ?_
  rw [mul_add, coeffMap_spec h1, coeffMap_spec h2, ← map_add, ← contract_add three_ne_zero]
  exact coeffMap_spec (by rw [mul_add, h1, h2, map_add])

lemma coeffMap_cube_mul (h f : R) : coeffMap (h ^ 3 * f) = h * coeffMap f := by
  obtain ⟨n, P, hP⟩ := exists_num_three f
  obtain ⟨m, Q, hQ⟩ := exists_num h
  refine den_pow_mul_cancel (n := m + n) ?_
  rw [coeffMap_spec (n := m + n) (P := Q ^ 3 * P) (by rw [map_mul, map_pow, ← hP, ← hQ]; ring),
    contract_cube_mul, map_mul, ← hQ, ← coeffMap_spec hP]
  ring

/-- A polynomial is recovered from the coefficients of `P`, `t P` and `t² P` at multiples of 3. -/
lemma decomp_poly (P : (ZMod 3)[X]) :
    X ^ 2 * P = X ^ 2 * contract 3 P ^ 3 + X * contract 3 (X * P) ^ 3
      + contract 3 (X ^ 2 * P) ^ 3 := by
  simp only [← ZMod.expand_card]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, contract_add three_ne_zero, map_add]
    linear_combination hp + hq
  | monomial n a =>
    have e : ∀ k, contract 3 (X ^ k * monomial n a) =
        if 3 ∣ n + k then monomial ((n + k) / 3) a else 0 := by
      intro k
      ext i
      rw [coeff_contract three_ne_zero, X_pow_mul_monomial, coeff_monomial]
      split_ifs with h
      · rw [coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
        exact if_congr (by omega) rfl rfl
      · rw [coeff_zero, Finsupp.single_apply, ite_eq_right (by omega)]
    have e0 := e 0
    have e1 := e 1
    rw [pow_zero, one_mul] at e0
    rw [pow_one] at e1
    rw [e0, e1, e 2]
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
      ⟨n / 3, by omega⟩
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [expand_monomial, X_pow_mul_monomial]; exact congrArg (monomial · a) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [expand_monomial, X_pow_mul_monomial]; exact congrArg (monomial · a) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      simp [expand_monomial, X_pow_mul_monomial, X_mul_monomial]; exact congrArg (monomial · a) (by omega)

lemma decomp (f : R) :
    (t : R) ^ 2 * f = t ^ 2 * coeffMap f ^ 3 + t * coeffMap (t * f) ^ 3
      + coeffMap (t ^ 2 * f) ^ 3 := by
  obtain ⟨n, P, hP⟩ := exists_num_three f
  have h1 : ι den ^ (3 * n) * (t * f) = ι (X * P) := by
    rw [map_mul, ← hP, coe_t]; ring
  have h2 : ι den ^ (3 * n) * (t ^ 2 * f) = ι (X ^ 2 * P) := by
    rw [map_mul, map_pow, ← hP, coe_t]; ring
  refine den_pow_mul_cancel (n := 3 * n) ?_
  have := congrArg ι (decomp_poly P)
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    ← coeffMap_spec hP, ← coeffMap_spec h1, ← coeffMap_spec h2, ← hP, ← coe_t] at this
  linear_combination this

/-- Evaluation at `t = 1`. -/
def ev : R →+* ZMod 3 := IsLocalization.Away.lift (g := evalRingHom 1) den (by
  simp only [den, coe_evalRingHom, eval_mul, eval_X, eval_add, eval_one]; decide)

lemma ev_ι (P : (ZMod 3)[X]) : ev (ι P) = P.eval 1 := IsLocalization.Away.lift_eq _ _ _

lemma dvd_of_ev_eq_zero {f : R} (h : ev f = 0) : (t - 1 : R) ∣ f := by
  obtain ⟨n, P, hP⟩ := exists_num f
  have : P.IsRoot 1 := by rw [IsRoot, ← ev_ι, ← hP, map_mul, h, mul_zero]
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 this
  refine (IsUnit.dvd_mul_left (isUnit_den.pow n)).1 ⟨ι Q, ?_⟩
  rw [hP, map_mul, map_sub, coe_t, C_1, map_one]

lemma ev_t : ev t = 1 := by rw [coe_t, ev_ι, eval_X]

/-- An element divisible by all powers of `t - 1` is zero. -/
lemma eq_zero_of_forall_pow_dvd {f : R} (h : ∀ n, (t - 1 : R) ^ n ∣ f) : f = 0 := by
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers den) R inferInstance
  have hI : Ideal.span {(t - 1 : R)} ≠ ⊤ := fun e ↦ by
    have := (Ideal.span_singleton_eq_top.1 e).map ev
    simp [ev_t] at this
  have := Ideal.iInf_pow_eq_bot_of_isDomain _ hI
  rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h n

end ContractingGroups
