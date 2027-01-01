module

public import ContractingGroups.Ranks.Sections
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Polynomial growth from bounded ranks
-/

public section

namespace ContractingRanks

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G (List X)] [FaithfulSMul G (List X)]
  (hs : IsSelfSimilar G X)

/-- The section at `u`, on the group fixing all words of length `l`. -/
noncomputable def coord (l : ℕ) (u : Level X l) : (levelHom hs l).ker →* G where
  toFun g := sec hs g u.1
  map_one' := sec_one hs _
  map_mul' g h := by
    have : h.1 • u.1 = u.1 := congrArg Subtype.val (DFunLike.congr_fun h.2 u)
    rw [Subgroup.coe_mul, sec_mul, this]

/-- An element that fixes level `l` and has trivial sections there is trivial. -/
lemma eq_one_of_coord (l : ℕ) (g : (levelHom hs l).ker) (hg : ∀ u, coord hs l u g = 1) :
    g = 1 := by
  have hfix : ∀ u : Level X l, g.1 • u.1 = u.1 := fun u ↦
    congrArg Subtype.val (DFunLike.congr_fun g.2 u)
  have hlong : ∀ w : List X, l ≤ w.length → g.1 • w = w := by
    intro w hw
    have hu : (w.take l).length = l := by rw [List.length_take]; lia
    have h1 := smul_append hs g.1 (w.take l) (w.drop l)
    have h2 : sec hs g.1 (w.take l) = 1 := hg ⟨w.take l, hu⟩
    rwa [h2, one_smul, hfix ⟨w.take l, hu⟩, List.take_append_drop] at h1
  apply Subtype.ext
  refine FaithfulSMul.eq_of_smul_eq_smul (α := List X) fun w ↦ ?_
  rw [Subgroup.coe_one, one_smul]
  rcases w with - | ⟨x, w⟩
  · exact smul_nil hs _
  · have h1 := hlong ((x :: w) ++ List.replicate l x) (by simp; lia)
    rw [smul_append hs] at h1
    exact (List.append_inj h1 (length_smul hs _ _)).1

lemma finite_pow {A : Set G} (hA : A.Finite) (m : ℕ) : (A ^ m).Finite := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact ih.mul hA

/-- Every nontrivial element has a power of infinite or of prime order. -/
lemma exists_pow_order {K : Type*} [Group K] {x : K} (hx : x ≠ 1) :
    ∃ k : ℕ, ∃ m : ℕ, (m = 0 ∧ ¬ IsOfFinOrder (x ^ k)) ∨ (m.Prime ∧ orderOf (x ^ k) = m) := by
  by_cases h : IsOfFinOrder x
  · have h1 : orderOf x ≠ 1 := fun h ↦ hx (orderOf_eq_one_iff.mp h)
    exact ⟨orderOf x / (orderOf x).minFac, (orderOf x).minFac, Or.inr
      ⟨Nat.minFac_prime h1, orderOf_pow_orderOf_div h.orderOf_pos.ne' (Nat.minFac_dvd _)⟩⟩
  · exact ⟨1, 0, Or.inl ⟨rfl, by rwa [pow_one]⟩⟩

variable [Finite X] {b : ℕ}

/-- A bounded number of sections detects the elements fixing level `l`. -/
lemma exists_detecting (hZ : RankLE ℤ G b) (hF : ∀ p : ℕ, p.Prime → RankLE (ZMod p) G b) (l : ℕ) :
    ∃ I : Finset (Level X l), I.card ≤ b * (Nat.card X + 1) ∧
      ∀ g : (levelHom hs l).ker, (∀ u ∈ I, coord hs l u g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite (Level X l)
  let S : Set (Finset (Level X l)) :=
    {I | ∀ g : (levelHom hs l).ker, (∀ u ∈ I, coord hs l u g = 1) → g = 1}
  have hS : S.Nonempty :=
    ⟨Finset.univ, fun g hg ↦ eq_one_of_coord hs l g fun u ↦ hg u (Finset.mem_univ u)⟩
  obtain ⟨I, hI, hmin⟩ := (Set.toFinite S).exists_minimal hS
  refine ⟨I, ?_, hI⟩
  have hex : ∀ u : I, ∃ a : (levelHom hs l).ker, a ≠ 1 ∧
      ∀ w ∈ I, w ≠ u.1 → coord hs l w a = 1 := by
    intro u
    by_contra hcon
    push Not at hcon
    have hmem : I.erase u.1 ∈ S := by
      intro g hg
      by_contra hne
      obtain ⟨w, hw, hwu, hw1⟩ := hcon g hne
      exact hw1 (hg w (Finset.mem_erase.mpr ⟨hwu, hw⟩))
    exact Finset.notMem_erase u.1 I (hmin hmem (Finset.erase_subset _ _) u.2)
  choose a ha1 ha using hex
  choose k t ht using fun u ↦ exists_pow_order (ha1 u)
  have hrange : ∀ u ∈ (Finset.univ : Finset I), t u ∈ Finset.range (Nat.card X + 1) := by
    intro u _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    rcases ht u with ⟨h, -⟩ | ⟨hp, ho⟩
    · rw [h]; exact Nat.zero_le _
    · exact prime_le_card hs hp ((Subgroup.orderOf_coe _).trans ho)
  have hfib : ∀ m ∈ Finset.range (Nat.card X + 1),
      ((Finset.univ : Finset I).filter fun u ↦ t u = m).card ≤ b := by
    intro m _
    rw [← Fintype.card_subtype]
    have hgen : ∀ (A : Type) [AddCommGroup A], RankLE A G b →
        (∀ u : {u : I // t u = m}, ∃ φ : Multiplicative A →* (levelHom hs l).ker,
          Function.Injective φ ∧ ∀ y, ∃ n : ℤ, φ y = (a u.1 ^ k u.1) ^ n) →
        Fintype.card {u : I // t u = m} ≤ b := by
      intro A _ hA hφ
      choose φ hφ1 hφ2 using hφ
      refine (hA.of_injective _ (Subgroup.subtype_injective _)).card_le
        (fun u : I ↦ coord hs l u.1) (fun g hg ↦ hI g fun u hu ↦ hg ⟨u, hu⟩)
        Subtype.val Subtype.val_injective φ hφ1 ?_
      intro w u hwu y
      obtain ⟨n, hn⟩ := hφ2 u y
      rw [hn, map_zpow, map_pow, ha u.1 w.1 w.2 (fun h ↦ hwu (Subtype.ext h)), one_pow, one_zpow]
    by_cases hm : m.Prime
    · refine hgen (ZMod m) (hF m hm) fun u ↦ ?_
      rcases ht u.1 with ⟨h, -⟩ | ⟨-, ho⟩
      · rw [← u.2, h] at hm
        exact absurd hm Nat.not_prime_zero
      · exact exists_hom_zmod (ho.trans u.2)
    · refine hgen ℤ hZ fun u ↦ ?_
      rcases ht u.1 with ⟨-, h⟩ | ⟨hp, -⟩
      · exact exists_hom_int h
      · exact absurd (u.2 ▸ hp) hm
  have := Finset.card_le_mul_card_image_of_maps_to hrange b hfib
  simpa using this

/-- Exponential bound for balls of radius `2 ^ n`. -/
lemma exists_ball_bound (hZ : RankLE ℤ G b) (hF : ∀ p : ℕ, p.Prime → RankLE (ZMod p) G b)
    [Nonempty X] {A : Set G} {k : ℕ} (hA : A.Finite) (hA1 : 1 ∈ A) (hAi : A⁻¹ = A)
    (hsec : ∀ n : ℕ, ∀ g ∈ A ^ 2 ^ n, ∀ v : List X, v.length = k * n → sec hs g v ∈ A) :
    ∃ C : ℕ, ∀ n : ℕ, (A ^ 2 ^ n).ncard ≤ C ^ (n + 1) := by
  classical
  let d := Nat.card X
  let M := b * (d + 1)
  have hd : 1 ≤ d := Nat.card_pos
  have hAc : 1 ≤ A.ncard := (Set.ncard_pos hA).mpr ⟨1, hA1⟩
  refine ⟨(d ^ k) ^ M * (A.ncard ^ M * ((d ^ k) ^ (b * (b + 1))) ^ d), fun n ↦ ?_⟩
  let l := k * (n + 1)
  obtain ⟨I, hIc, hI⟩ := exists_detecting hs hZ hF l
  have hq : Nat.card (Level X l) = (d ^ k) ^ (n + 1) := by rw [card_level, ← pow_mul]
  have hq1 : 1 ≤ (d ^ k) ^ (n + 1) := Nat.pow_pos (Nat.pow_pos hd)
  have hneY : Nonempty (Level X l) := ⟨⟨List.replicate l (Classical.arbitrary X), by simp⟩⟩
  -- the elements that fix the words in `I` and have trivial sections there
  let L : Subgroup G :=
    { carrier := {g | ∀ u ∈ I, g • u.1 = u.1 ∧ sec hs g u.1 = 1}
      one_mem' := fun u _ ↦ ⟨one_smul _ _, sec_one hs _⟩
      mul_mem' := fun {g h} hg hh u hu ↦ by
        rw [mul_smul, sec_mul, (hh u hu).1, (hh u hu).2, (hg u hu).1, (hg u hu).2]
        exact ⟨rfl, mul_one 1⟩
      inv_mem' := fun {g} hg u hu ↦ by
        have h1 : g⁻¹ • u.1 = u.1 := inv_smul_eq_iff.mpr (hg u hu).1.symm
        refine ⟨h1, ?_⟩
        have h2 := sec_mul hs g g⁻¹ u.1
        rwa [mul_inv_cancel, sec_one, h1, (hg u hu).2, one_mul, eq_comm] at h2 }
  let ψ : L →* Equiv.Perm (Level X l) := (levelHom hs l).comp L.subtype
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have := hI ⟨g.1, hg⟩ fun u hu ↦ (g.2 u hu).2
    exact Subtype.ext (congrArg (fun x : (levelHom hs l).ker ↦ x.1) this)
  have hLfin : Finite L := Finite.of_injective ψ hψ
  have hL : Nat.card L ≤ (((d ^ k) ^ (n + 1)) ^ (b * (b + 1))) ^ d := by
    rw [← hq]
    refine card_le_of_perm ψ hψ
      (fun p hp ↦ (hF p hp).of_injective L.subtype L.subtype_injective) ?_
    intro p hp x hx
    exact prime_le_card hs hp ((Subgroup.orderOf_coe x).trans hx)
  have hfinpow : ∀ m, (A ^ m).Finite := finite_pow hA
  -- the elements of the larger ball that fix the words in `I`
  have hQf : {g ∈ A ^ 2 ^ (n + 1) | ∀ u ∈ I, g • u.1 = u.1}.Finite :=
    (hfinpow _).subset (Set.sep_subset _ _)
  let Q : Finset G := hQf.toFinset
  have hQ : Q.card ≤ Nat.card L * A.ncard ^ I.card := by
    have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Q)
      (f := fun g (u : I) ↦ sec hs g u.1.1)
      (t := Fintype.piFinset fun _ : I ↦ hA.toFinset) (by
        intro g hg
        rw [Fintype.mem_piFinset]
        intro u
        rw [Set.Finite.mem_toFinset]
        exact hsec (n + 1) g (hQf.mem_toFinset.mp hg).1 _ u.1.2)
      (Nat.card L) (by
        intro c _
        rcases (Q.filter fun g ↦ (fun u : I ↦ sec hs g u.1.1) = c).eq_empty_or_nonempty with h | h
        · rw [h]; simp
        obtain ⟨g₀, hg₀⟩ := h
        rw [Finset.mem_filter] at hg₀
        rw [← Set.ncard_coe_finset]
        change _ ≤ (L : Set G).ncard
        refine Set.ncard_le_ncard_of_injOn (fun g ↦ g₀⁻¹ * g) ?_
          (fun x _ y _ hxy ↦ mul_left_cancel hxy) (Set.toFinite _)
        intro g hg u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hg
        have h1 := (hQf.mem_toFinset.mp hg₀.1).2 u hu
        have h2 := (hQf.mem_toFinset.mp hg.1).2 u hu
        have h3 : (g₀⁻¹ * g) • u.1 = u.1 := by rw [mul_smul, h2, inv_smul_eq_iff, h1]
        refine ⟨h3, ?_⟩
        have h4 := sec_mul hs g₀ (g₀⁻¹ * g) u.1
        rw [mul_inv_cancel_left, h3] at h4
        have h5 : sec hs g u.1 = sec hs g₀ u.1 := congrFun (hg.2.trans hg₀.2.symm) ⟨u, hu⟩
        rw [h5] at h4
        exact left_eq_mul.mp h4)
    rw [Fintype.card_piFinset] at h1
    simpa [Set.ncard_eq_toFinset_card _ hA] using h1
  have hinv : ∀ m, ∀ g ∈ A ^ m, g⁻¹ ∈ A ^ m := fun m g hg ↦ by
    rw [← Set.mem_inv, ← inv_pow, hAi]
    exact hg
  have hball : (A ^ 2 ^ n).ncard ≤ Q.card * Nat.card (Level X l) ^ I.card := by
    have := Fintype.ofFinite (Level X l)
    have h1 := Finset.card_le_mul_card_image_of_maps_to (s := (hfinpow (2 ^ n)).toFinset)
      (f := fun g (u : I) ↦ levelHom hs l g u.1) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) Q.card (by
        intro c _
        rcases ((hfinpow (2 ^ n)).toFinset.filter
          fun g ↦ (fun u : I ↦ levelHom hs l g u.1) = c).eq_empty_or_nonempty with h | h
        · rw [h]; simp
        obtain ⟨g₀, hg₀⟩ := h
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hg₀
        refine Finset.card_le_card_of_injOn (fun g ↦ g₀⁻¹ * g) ?_
          (fun x _ y _ hxy ↦ mul_left_cancel hxy)
        intro g hg
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hg
        refine hQf.mem_toFinset.mpr ⟨?_, fun u hu ↦ ?_⟩
        · rw [pow_succ, mul_two, pow_add]
          exact Set.mul_mem_mul (hinv _ _ hg₀.1) hg.1
        · have h5 : g • u.1 = g₀ • u.1 :=
            congrArg Subtype.val (congrFun (hg.2.trans hg₀.2.symm) ⟨u, hu⟩)
          rw [mul_smul, h5, inv_smul_smul])
    rw [Set.ncard_eq_toFinset_card _ (hfinpow _)]
    simpa [Nat.card_eq_fintype_card] using h1
  calc (A ^ 2 ^ n).ncard ≤ Q.card * Nat.card (Level X l) ^ I.card := hball
    _ ≤ ((((d ^ k) ^ (n + 1)) ^ (b * (b + 1))) ^ d * A.ncard ^ M) * ((d ^ k) ^ (n + 1)) ^ M := by
        rw [hq]
        exact Nat.mul_le_mul (hQ.trans (Nat.mul_le_mul hL (Nat.pow_le_pow_right hAc hIc)))
          (Nat.pow_le_pow_right hq1 hIc)
    _ ≤ ((((d ^ k) ^ (n + 1)) ^ (b * (b + 1))) ^ d * (A.ncard ^ M) ^ (n + 1)) *
          ((d ^ k) ^ (n + 1)) ^ M := by
        exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero n) _))
    _ = ((d ^ k) ^ M * (A.ncard ^ M * ((d ^ k) ^ (b * (b + 1))) ^ d)) ^ (n + 1) := by ring

include hs in
/-- Bounded ranks imply polynomial growth. -/
theorem hasPolynomialGrowth [Group.FG G] (hc : IsContracting G X)
    (hr : Group.HasBoundedAbelianRanks G) : Group.HasPolynomialGrowth G := by
  obtain ⟨b, hZ, hF⟩ := hr
  obtain ⟨A, k, hA, hA1, hAi, hAg, hsec⟩ := exists_contracting_set hs hc
  refine ⟨A, hA, hA1, hAi, hAg, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton G := ⟨fun g h ↦ FaithfulSMul.eq_of_smul_eq_smul (α := List X) fun w ↦
      Subsingleton.elim _ _⟩
    exact ⟨1, 0, fun n ↦ ⟨Set.toFinite _, by
      simpa using Set.ncard_le_one_of_subsingleton (A ^ n)⟩⟩
  obtain ⟨C, hC⟩ := exists_ball_bound hs hZ hF hA hA1 hAi hsec
  refine ⟨4 ^ C, C, fun m ↦ ⟨finite_pow hA m, ?_⟩⟩
  have h1 : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self one_lt_two m).le
  have h2 : 2 ^ (Nat.log 2 m + 1 + 1) ≤ 4 * (m + 1) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have := Nat.pow_log_le_self 2 hm
      rw [pow_succ, pow_succ]
      lia
  calc (A ^ m).ncard ≤ (A ^ 2 ^ (Nat.log 2 m + 1)).ncard :=
        Set.ncard_le_ncard (Set.pow_subset_pow_right hA1 h1) (finite_pow hA _)
    _ ≤ C ^ (Nat.log 2 m + 1 + 1) := hC _
    _ ≤ (2 ^ C) ^ (Nat.log 2 m + 1 + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = (2 ^ (Nat.log 2 m + 1 + 1)) ^ C := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (4 * (m + 1)) ^ C := Nat.pow_le_pow_left h2 _
    _ = 4 ^ C * (m + 1) ^ C := mul_pow _ _ _

end ContractingRanks
