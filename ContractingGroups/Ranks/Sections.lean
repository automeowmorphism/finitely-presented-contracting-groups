module

public import ContractingGroups.Ranks.Statement
public import ContractingGroups.Ranks.PGroup
public import Mathlib.GroupTheory.Finiteness

/-!
# Sections of a faithful self-similar action
-/

@[expose] public section

namespace ContractingRanks

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G (List X)]

lemma smul_nil (hs : IsSelfSimilar G X) (g : G) : g • ([] : List X) = [] := by
  rcases h : g • ([] : List X) with - | ⟨x, w⟩
  · rfl
  · obtain ⟨k, y, hk⟩ := hs g⁻¹ x
    have h1 := hk w
    rw [← h, inv_smul_smul] at h1
    simp at h1

lemma length_smul (hs : IsSelfSimilar G X) (v : List X) : ∀ g : G, (g • v).length = v.length := by
  induction v with
  | nil => intro g; rw [smul_nil hs]
  | cons x v ih =>
    intro g
    obtain ⟨h, y, hy⟩ := hs g x
    rw [hy, List.length_cons, List.length_cons, ih]

lemma exists_isSectionAt (hs : IsSelfSimilar G X) (v : List X) :
    ∀ g : G, ∃ h, IsSectionAt g v h := by
  induction v with
  | nil => exact fun g ↦ ⟨g, fun w ↦ by simp [smul_nil hs]⟩
  | cons x v ih =>
    intro g
    obtain ⟨h, y, hy⟩ := hs g x
    obtain ⟨k, hk⟩ := ih h
    exact ⟨k, fun w ↦ by rw [List.cons_append, hy, hk, hy, List.cons_append]⟩

variable [FaithfulSMul G (List X)]

lemma isSectionAt_unique {g h k : G} {v : List X} (hh : IsSectionAt g v h)
    (hk : IsSectionAt g v k) : h = k :=
  FaithfulSMul.eq_of_smul_eq_smul (α := List X) fun w ↦
    List.append_cancel_left ((hh w).symm.trans (hk w))

/-- The section of `g` at the word `v`. -/
noncomputable def sec (hs : IsSelfSimilar G X) (g : G) (v : List X) : G :=
  (exists_isSectionAt hs v g).choose

variable (hs : IsSelfSimilar G X)

omit [FaithfulSMul G (List X)] in
lemma isSectionAt_sec (g : G) (v : List X) : IsSectionAt g v (sec hs g v) :=
  (exists_isSectionAt hs v g).choose_spec

lemma sec_eq {g h : G} {v : List X} (hh : IsSectionAt g v h) : sec hs g v = h :=
  isSectionAt_unique (isSectionAt_sec hs g v) hh

omit [FaithfulSMul G (List X)] in
lemma smul_append (g : G) (v w : List X) : g • (v ++ w) = g • v ++ sec hs g v • w :=
  isSectionAt_sec hs g v w

lemma sec_mul (g h : G) (v : List X) : sec hs (g * h) v = sec hs g (h • v) * sec hs h v :=
  sec_eq hs fun w ↦ by rw [mul_smul, smul_append hs h, smul_append hs g, mul_smul, mul_smul]

lemma sec_one (v : List X) : sec hs (1 : G) v = 1 :=
  sec_eq hs fun w ↦ by simp

lemma sec_append (g : G) (v w : List X) : sec hs g (v ++ w) = sec hs (sec hs g v) w :=
  sec_eq hs fun u ↦ by
    rw [List.append_assoc, smul_append hs g v, smul_append hs _ w, smul_append hs g v w,
      List.append_assoc]

lemma sec_nil (g : G) : sec hs g [] = g :=
  sec_eq hs fun w ↦ by simp [smul_nil hs]

/-- Words of length `l`. -/
abbrev Level (X : Type*) (l : ℕ) : Type _ := {v : List X // v.length = l}

instance [Finite X] (l : ℕ) : Finite (Level X l) :=
  inferInstanceAs (Finite (List.Vector X l))

lemma card_level [Finite X] (l : ℕ) : Nat.card (Level X l) = Nat.card X ^ l := by
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card (α := X), ← card_vector l]
  exact (Nat.card_congr (Equiv.refl (List.Vector X l))).trans Nat.card_eq_fintype_card

/-- The action on words of length `l`. -/
def levelHom (l : ℕ) : G →* Equiv.Perm (Level X l) where
  toFun g :=
    { toFun := fun v ↦ ⟨g • v.1, by rw [length_smul hs, v.2]⟩
      invFun := fun v ↦ ⟨g⁻¹ • v.1, by rw [length_smul hs, v.2]⟩
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul]

include hs in
/-- An element of prime order `p` moves `p` letters below some word. -/
lemma prime_le_card [Finite X] {p : ℕ} (hp : p.Prime) {g : G} (hg : orderOf g = p) :
    p ≤ Nat.card X := by
  by_contra hlt
  push Not at hlt
  have key : ∀ v : List X, ∀ g : G, g ^ p = 1 → g • v = v := by
    intro v
    induction v with
    | nil => exact fun g _ ↦ smul_nil hs g
    | cons x v ih =>
      intro g hg
      have h1 : levelHom hs 1 g = 1 := by
        have h2 : levelHom hs 1 g ^ p = 1 := by rw [← map_pow, hg, map_one]
        rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h2) with h | h
        · exact orderOf_eq_one_iff.mp h
        · have := orderOf_perm_le (Y := Level X 1) ⟨⟨[x], rfl⟩⟩ hp (e := 1) _ (by rw [h, pow_one])
          rw [h, card_level, pow_one] at this
          lia
      have hx : g • [x] = [x] := congrArg Subtype.val
        (DFunLike.congr_fun h1 (⟨[x], rfl⟩ : Level X 1))
      have hpow : ∀ n : ℕ, g ^ n • [x] = [x] ∧ sec hs (g ^ n) [x] = sec hs g [x] ^ n := by
        intro n
        induction n with
        | zero => simp [sec_one]
        | succ n ihn =>
          refine ⟨by rw [pow_succ, mul_smul, hx, ihn.1], ?_⟩
          rw [pow_succ, sec_mul, hx, ihn.2, pow_succ]
      have h3 : sec hs g [x] ^ p = 1 := by rw [← (hpow p).2, hg, sec_one]
      have h4 := smul_append hs g [x] v
      rwa [hx, ih _ h3] at h4
  have : g = 1 := FaithfulSMul.eq_of_smul_eq_smul (α := List X) fun v ↦ by
    rw [key v g (hg ▸ pow_orderOf_eq_one g), one_smul]
  rw [this, orderOf_one] at hg
  exact hp.one_lt.ne hg

/-- A finite symmetric generating set `A` such that sections halve the length. -/
lemma exists_contracting_set [Group.FG G] (hc : IsContracting G X) :
    ∃ (A : Set G) (k : ℕ), A.Finite ∧ 1 ∈ A ∧ A⁻¹ = A ∧ Subgroup.closure A = ⊤ ∧
      ∀ n : ℕ, ∀ g ∈ A ^ 2 ^ n, ∀ v : List X, v.length = k * n → sec hs g v ∈ A := by
  obtain ⟨N, hN, hc⟩ := hc
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let B : Set G := insert 1 (N ∪ S)
  have hB : B.Finite := (hN.union hSf).insert 1
  let A : Set G := B ∪ B⁻¹
  have hA : A.Finite := hB.union hB.inv
  have hNA : N ⊆ A := fun x hx ↦ Or.inl (Or.inr (Or.inl hx))
  have hA1 : 1 ∈ A := Or.inl (Or.inl rfl)
  choose f hf using hc
  obtain ⟨k, hk⟩ := ((hA.mul hA).image f).bddAbove
  have hkey : ∀ g ∈ A * A, ∀ v : List X, v.length = k → sec hs g v ∈ A := by
    intro g hg v hv
    obtain ⟨h, hh, hsec⟩ := hf g v (hv ▸ hk ⟨g, hg, rfl⟩)
    rw [sec_eq hs hsec]
    exact hNA hh
  have hhalf : ∀ m : ℕ, ∀ g ∈ (A * A) ^ m, ∀ v : List X, v.length = k → sec hs g v ∈ A ^ m := by
    intro m
    induction m with
    | zero =>
      intro g hg v _
      rw [pow_zero, Set.mem_one] at hg ⊢
      rw [hg, sec_one]
    | succ m ih =>
      intro g hg v hv
      rw [pow_succ] at hg ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      simp only [sec_mul]
      exact Set.mul_mem_mul (ih x hx _ (by rw [length_smul hs, hv])) (hkey y hy v hv)
  refine ⟨A, k, hA, hA1, ?_, ?_, ?_⟩
  · simp [A, Set.union_comm]
  · rw [eq_top_iff, ← hS]
    exact Subgroup.closure_mono fun x hx ↦ Or.inl (Or.inr (Or.inr hx))
  · intro n
    induction n with
    | zero =>
      intro g hg v hv
      obtain rfl : v = [] := List.length_eq_zero_iff.mp (by simpa using hv)
      simpa [sec_nil] using hg
    | succ n ih =>
      intro g hg v hv
      rw [← List.take_append_drop k v, sec_append]
      apply ih
      · apply hhalf _ _ _ _ (by rw [List.length_take, hv]; grind)
        rwa [← pow_two, ← pow_mul, ← pow_succ']
      · rw [List.length_drop, hv]; grind

end ContractingRanks
