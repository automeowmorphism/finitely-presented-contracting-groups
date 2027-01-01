module

public import ContractingGroups.Bound
public import ContractingGroups.Defs
public import Mathlib.Data.Int.Interval

/-!
# The self-similar action of Kochloukova and Sidki

The action on words over an alphabet with 27 letters comes from the virtual endomorphism
`(f, 3z) ↦ (f₁ + 2f₂, z)` for `f = f₀³ + t f₁³ + t² f₂³` divisible by `t - 1`.
-/

open Polynomial

@[expose] public noncomputable section

namespace ContractingGroups

open Grp

/-- The map `f₀³ + t f₁³ + t² f₂³ ↦ f₁ + 2f₂`, written as the coefficient map after
multiplication by `(t - 1) / t²`. -/
def κ (f : R) : R := coeffMap ((t - 1) * (t⁻¹ : Rˣ) ^ 2 * f)

lemma κ_add (f g : R) : κ (f + g) = κ f + κ g := by rw [κ, mul_add, coeffMap_add]; rfl

lemma κ_cube_mul (h f : R) : κ (h ^ 3 * f) = h * κ f := by
  rw [κ, mul_left_comm, coeffMap_cube_mul]; rfl

lemma κ_zero : κ 0 = 0 := by simpa using κ_cube_mul 0 0

lemma κ_t_sub_one : κ (t - 1) = 1 := by
  have h3 : (3 : R) = 0 := by
    rw [← map_ofNat ι 3, show (3 : (ZMod 3)[X]) = 0 from CharP.ofNat_eq_zero _ 3, map_zero]
  have e : (t - 1 : R) * (t⁻¹ : Rˣ) ^ 2 * (t - 1)
      = ((t⁻¹ : Rˣ) : R) ^ 3 * ι (X ^ 3 + X ^ 2 + X) := by
    have : ((t⁻¹ : Rˣ) : R) * t = 1 := Units.inv_mul t
    simp only [map_add, map_pow, ← coe_t]
    linear_combination (-(t : R) * ((t⁻¹ : Rˣ) : R) ^ 2) * h3
      + (-((t⁻¹ : Rˣ) : R) ^ 2 * ((t : R) ^ 2 + t + 1)) * this
  have h1 : coeffMap (ι (X ^ 3 + X ^ 2 + X)) = ι X := by
    have := coeffMap_spec (n := 0) (P := X ^ 3 + X ^ 2 + X) (f := ι (X ^ 3 + X ^ 2 + X)) (by simp)
    rw [pow_zero, one_mul] at this
    rw [this]
    congr 1
    ext n
    simp only [coeff_contract three_ne_zero, coeff_add, coeff_X_pow, coeff_X]
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp
  rw [κ, e, coeffMap_cube_mul, h1, ← coe_t, Units.inv_mul]

lemma sizeLE_kappa {m : ℕ} {f : R} (h : SizeLE m f) : SizeLE ((m + 4) / 3) (κ f) := by
  have h1 : SizeLE 1 (t - 1 : R) := by
    rw [sub_eq_add_neg]
    exact SizeLE.t.add (by simpa using ((SizeLE.const 1).mono zero_le_one).neg)
  refine SizeLE.coeffMap (m := m + 2) ?_
  refine SizeLE.mono (m := 2 + m) (SizeLE.mul ?_ h) (by omega)
  refine ⟨(X - 1) * (X + 1) ^ 2, by compute_degree; omega, ?_⟩
  have : ((t⁻¹ : Rˣ) : R) * t = 1 := Units.inv_mul t
  simp only [map_mul, map_sub, map_pow, map_add, map_one, ι_den, ← coe_t, ← coe_s]
  linear_combination ((t : R) - 1) * s ^ 2 * (((t⁻¹ : Rˣ) : R) * t + 1) * this

/-- The alphabet, with 27 letters. -/
abbrev Letter := ZMod 3 × ZMod 3 × ZMod 3

/-- The quotient `(i + p - p') / 3`, where `p'` is the residue of `i + p` in `{0, 1, 2}`. -/
def carry (i : ℤ) (p : ZMod 3) : ℤ := (i + p.val - ((i + p : ZMod 3).val)) / 3

lemma three_mul_carry (i : ℤ) (p : ZMod 3) :
    3 * carry i p = i + p.val - ((i + p : ZMod 3).val) := by
  refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_)
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]

/-- The action on letters. -/
def onLetter (g : Grp) (x : Letter) : Letter :=
  (ev g.f + ev (u g.i g.j) * x.1, g.i + x.2.1, g.j + x.2.2)

/-- The representative `(c, r)` of the coset of a letter. -/
def rep (x : Letter) : Grp := ⟨ι (C x.1), x.2.1.val, x.2.2.val⟩

/-- The translation part of `rep (g x)⁻¹ * g * rep x`. -/
def arg (g : Grp) (x : Letter) : R :=
  (u (rep (onLetter g x)).i (rep (onLetter g x)).j)⁻¹ *
    (g.f + u g.i g.j * (rep x).f - (rep (onLetter g x)).f)

/-- The section of `g` at the letter `x`. -/
def sec (g : Grp) (x : Letter) : Grp := ⟨κ (arg g x), carry g.i x.2.1, carry g.j x.2.2⟩

lemma ev_u_mul (i j k l : ℤ) : ev (u (i + k) (j + l)) = ev (u i j) * ev (u k l) := by
  rw [u_add, Units.val_mul, map_mul]

lemma onLetter_one (x : Letter) : onLetter 1 x = x := by
  simp [onLetter, one_def, u_zero]

lemma onLetter_mul (g h : Grp) (x : Letter) : onLetter (g * h) x = onLetter g (onLetter h x) := by
  simp only [onLetter, mul_def, ev_u_mul, map_add, map_mul, Int.cast_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

lemma sec_one (x : Letter) : sec 1 x = 1 := by
  have h : arg 1 x = 0 := by
    rw [arg, onLetter_one]; simp [one_def, u_zero]
  have hc (p : ZMod 3) : carry 0 p = 0 := by simp [carry]
  rw [sec, h, κ_zero]
  exact Grp.ext rfl (hc _) (hc _)

lemma u_carry (g : Grp) (x : Letter) : u (carry g.i x.2.1) (carry g.j x.2.2) ^ 3
    = u g.i g.j * u (rep x).i (rep x).j * (u (rep (onLetter g x)).i (rep (onLetter g x)).j)⁻¹ := by
  rw [← u_neg, ← u_add, ← u_add]
  have h1 := three_mul_carry g.i x.2.1
  have h2 := three_mul_carry g.j x.2.2
  have h (i j : ℤ) : u i j ^ 3 = u (3 * i) (3 * j) := by
    rw [pow_succ, pow_two, ← u_add, ← u_add]; congr 1 <;> ring
  rw [h, h1, h2]
  congr 1

lemma sec_mul (g h : Grp) (x : Letter) : sec (g * h) x = sec g (onLetter h x) * sec h x := by
  have hc (i k : ℤ) (p : ZMod 3) : carry (i + k) p = carry i (k + p) + carry k p := by
    have h1 := three_mul_carry (i + k) p
    have h2 := three_mul_carry i (k + p)
    have h3 := three_mul_carry k p
    have : ((i + k : ℤ) : ZMod 3) + p = i + (k + p) := by push_cast; ring
    rw [this] at h1
    omega
  refine Grp.ext ?_ (hc _ _ _) (hc _ _ _)
  change κ _ = κ _ + (u (carry g.i (onLetter h x).2.1) (carry g.j (onLetter h x).2.2) : R) * κ _
  rw [← κ_cube_mul, ← κ_add, ← Units.val_pow_eq_pow_val, u_carry]
  congr 1
  simp only [arg, onLetter_mul]
  simp only [mul_def, u_add, Units.val_mul]
  have := Units.mul_inv (u (rep (onLetter h x)).i (rep (onLetter h x)).j)
  linear_combination (-(u g.i g.j : R) *
    ((u (rep (onLetter g (onLetter h x))).i (rep (onLetter g (onLetter h x))).j)⁻¹ : Rˣ) *
    (h.f + u h.i h.j * (rep x).f - (rep (onLetter h x)).f)) * this

/-- The action on words. -/
def onWord : Grp → List Letter → List Letter
  | _, [] => []
  | g, x :: w => onLetter g x :: onWord (sec g x) w

instance : MulAction Grp (List Letter) where
  smul := onWord
  one_smul w := by
    change onWord 1 w = w
    induction w with
    | nil => rfl
    | cons x w ih => rw [onWord, onLetter_one, sec_one, ih]
  mul_smul g h w := by
    change onWord (g * h) w = onWord g (onWord h w)
    induction w generalizing g h with
    | nil => rfl
    | cons x w ih => rw [onWord, onLetter_mul, sec_mul, ih]; rfl

lemma smul_nil (g : Grp) : g • ([] : List Letter) = [] := rfl

lemma smul_cons (g : Grp) (x : Letter) (w : List Letter) :
    g • (x :: w) = onLetter g x :: sec g x • w := rfl

theorem isSelfSimilar : MulAction.IsSelfSimilar Grp Letter :=
  fun g x ↦ ⟨sec g x, onLetter g x, smul_cons g x⟩

/-- The section at a word. -/
def secWord : Grp → List Letter → Grp
  | g, [] => g
  | g, x :: v => secWord (sec g x) v

lemma isSectionAt_secWord (g : Grp) (v : List Letter) :
    MulAction.IsSectionAt g v (secWord g v) := by
  induction v generalizing g with
  | nil => exact fun w ↦ rfl
  | cons x v ih =>
    intro w
    rw [List.cons_append, smul_cons, smul_cons, ih]; rfl

theorem isSelfReplicating : MulAction.IsSelfReplicating Grp Letter := by
  refine ⟨fun x y ↦ ?_, (0, 0, 0), fun h ↦ ?_⟩
  · let i : ℤ := y.2.1.val - x.2.1.val
    let j : ℤ := y.2.2.val - x.2.2.val
    refine ⟨⟨ι (C (y.1 - ev (u i j) * x.1)), i, j⟩, ?_⟩
    rw [smul_cons, smul_nil]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [onLetter, ev_ι, eval_C]; ring
    · simp [onLetter, i]
    · simp [onLetter, j]
  · set g : Grp := ⟨h.f ^ 3 * (t - 1), 3 * h.i, 3 * h.j⟩
    have h3 (k : ℤ) : ((3 * k : ℤ) : ZMod 3) = 0 := by
      rw [Int.cast_mul]; exact mul_eq_zero_of_left (by decide) _
    have hx : onLetter g (0, 0, 0) = (0, 0, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [onLetter, g, ev_t]
      · simp only [onLetter, g, h3, add_zero]
      · simp only [onLetter, g, h3, add_zero]
    have hs : sec g (0, 0, 0) = h := by
      have hc (k : ℤ) : carry (3 * k) 0 = k := by
        have := three_mul_carry (3 * k) 0
        rw [h3, add_zero, ZMod.val_zero] at this
        omega
      refine Grp.ext ?_ (hc _) (hc _)
      change κ (arg g _) = h.f
      have : arg g (0, 0, 0) = h.f ^ 3 * (t - 1) := by
        rw [arg, hx]; simp [rep, u_zero, g]
      rw [this, κ_cube_mul, κ_t_sub_one, mul_one]
    refine ⟨g, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, smul_cons, hx]; rfl
    · have := isSectionAt_secWord g [(0, 0, 0)]
      rwa [secWord, secWord, hs] at this

/-- The size of `g` is at most `m`. -/
def GrpSizeLE (m : ℕ) (g : Grp) : Prop := SizeLE m g.f ∧ g.i.natAbs + g.j.natAbs ≤ m

lemma GrpSizeLE.sec {m : ℕ} {g : Grp} (h : GrpSizeLE m g) (x : Letter) :
    GrpSizeLE ((m + 8) / 3) (sec g x) := by
  have hv (p : ZMod 3) : p.val ≤ 2 := Nat.le_of_lt_succ (ZMod.val_lt p)
  constructor
  · have h1 : SizeLE (m + 4) (arg g x) := by
      refine SizeLE.mono (m := 4 + m) (SizeLE.mul ?_ ?_) (by omega)
      · rw [← u_neg]
        refine (SizeLE.u _ _).mono ?_
        have h1 := hv (onLetter g x).2.1
        have h2 := hv (onLetter g x).2.2
        simp only [rep]
        omega
      · rw [sub_eq_add_neg]
        refine (h.1.add ?_).add ((SizeLE.const _).mono (Nat.zero_le _)).neg
        exact ((SizeLE.u _ _).mul (SizeLE.const _)).mono h.2
    exact sizeLE_kappa h1
  · have h1 := three_mul_carry g.i x.2.1
    have h2 := three_mul_carry g.j x.2.2
    have h3 := h.2
    have a1 := hv x.2.1
    have a2 := hv x.2.2
    have a3 := hv (g.i + x.2.1)
    have a4 := hv (g.j + x.2.2)
    simp only [ContractingGroups.sec]
    omega

lemma GrpSizeLE.secWord {m : ℕ} {g : Grp} (h : GrpSizeLE m g) {v : List Letter}
    (hv : m ≤ v.length + 4) : GrpSizeLE 4 (secWord g v) := by
  induction v generalizing m g with
  | nil => exact ⟨h.1.mono (by simpa using hv), h.2.trans (by simpa using hv)⟩
  | cons x v ih =>
    rw [List.length_cons] at hv
    rcases Nat.le_total m 4 with hm | hm
    · have h4 : GrpSizeLE 4 g := ⟨h.1.mono hm, h.2.trans hm⟩
      exact ih (h4.sec x) (by omega)
    · rcases hm.eq_or_lt with rfl | hm
      · exact ih (h.sec x) (by omega)
      · exact ih (h.sec x) (by omega)

lemma exists_grpSizeLE (g : Grp) : ∃ m, GrpSizeLE m g := by
  obtain ⟨m, hm⟩ := exists_sizeLE g.f
  exact ⟨m + (g.i.natAbs + g.j.natAbs), hm.mono (by omega), by omega⟩

lemma finite_setOf_grpSizeLE (m : ℕ) : {g | GrpSizeLE m g}.Finite := by
  have := (finite_setOf_sizeLE m).prod
    ((Set.finite_Icc (-m : ℤ) m).prod (Set.finite_Icc (-m : ℤ) m))
  refine (this.image fun p ↦ (⟨p.1, p.2.1, p.2.2⟩ : Grp)).subset fun g hg ↦ ?_
  have := hg.2
  have hi : g.i ∈ Set.Icc (-m : ℤ) m := ⟨by omega, by omega⟩
  have hj : g.j ∈ Set.Icc (-m : ℤ) m := ⟨by omega, by omega⟩
  exact ⟨(g.f, g.i, g.j), ⟨hg.1, hi, hj⟩, rfl⟩

theorem isContracting : MulAction.IsContracting Grp Letter := by
  refine ⟨{g | GrpSizeLE 4 g}, finite_setOf_grpSizeLE 4, fun g ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_grpSizeLE g
  exact ⟨m, fun v hv ↦ ⟨secWord g v, hm.secWord (by omega), isSectionAt_secWord g v⟩⟩

end ContractingGroups
