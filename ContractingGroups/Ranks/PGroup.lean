module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Finite groups with bounded elementary abelian ranks

A finite group with bounded elementary abelian ranks that acts faithfully
on a set with `q` elements has at most `q ^ c` elements, where `c` depends only
on the rank bound and on the primes that divide the order of the group.
-/

@[expose] public section

namespace ContractingRanks

variable {G K : Type*} [Group G] [Group K]

/-- Every subgroup of `G` isomorphic to `A ^ n` satisfies `n ≤ b`. -/
def RankLE (A : Type*) [AddGroup A] (G : Type*) [Group G] (b : ℕ) : Prop :=
  ∀ (H : Subgroup G) (n : ℕ), Nonempty (H ≃* Multiplicative (Fin n → A)) → n ≤ b

lemma RankLE.of_injective {A : Type*} [AddGroup A] {b : ℕ} (h : RankLE A G b)
    (f : K →* G) (hf : Function.Injective f) : RankLE A K b := by
  rintro H n ⟨e⟩
  exact h (H.map f) n ⟨(H.equivMapOfInjective f hf).symm.trans e⟩

/-- Copies of `A` that are separated by coordinates `c l` generate a power of `A`. -/
lemma RankLE.card_le {A : Type*} [AddCommGroup A] {b : ℕ} (h : RankLE A K b)
    {ι κ : Type*} [Fintype ι] (c : κ → K →* G) (hc : ∀ x, (∀ l, c l x = 1) → x = 1)
    (j : ι → κ) (hj : Function.Injective j)
    (φ : ι → Multiplicative A →* K) (hφ : ∀ i, Function.Injective (φ i))
    (hcφ : ∀ l i, l ≠ j i → ∀ y, c l (φ i y) = 1) : Fintype.card ι ≤ b := by
  classical
  have hcomm : Pairwise fun i i' ↦ ∀ x y, Commute (φ i x) (φ i' y) := by
    intro i i' hii' x y
    have : φ i x * φ i' y * (φ i' y * φ i x)⁻¹ = 1 := by
      apply hc
      intro l
      by_cases hl : l = j i
      · subst hl
        simp [hcφ (j i) i' (hj.ne hii')]
      · simp [hcφ l i hl]
    exact mul_inv_eq_one.mp this
  have hcoord : ∀ (f : ι → Multiplicative A) (i : ι),
      c (j i) (MonoidHom.noncommPiCoprod φ hcomm f) = c (j i) (φ i (f i)) := by
    intro f i
    have : (c (j i)).comp (MonoidHom.noncommPiCoprod φ hcomm) =
        ((c (j i)).comp (φ i)).comp (Pi.evalMonoidHom _ i) := by
      apply MonoidHom.pi_ext
      intro i' y
      by_cases hii' : i = i'
      · subst hii'; simp
      · simp [hcφ (j i) i' (hj.ne hii'), Pi.mulSingle_eq_of_ne hii']
    exact DFunLike.congr_fun this f
  have hinj : Function.Injective (MonoidHom.noncommPiCoprod φ hcomm) := by
    rw [injective_iff_map_eq_one]
    intro f hf
    funext i
    apply hφ i
    rw [Pi.one_apply, map_one]
    apply hc
    intro l
    by_cases hl : l = j i
    · subst hl
      rw [← hcoord, hf, map_one]
    · exact hcφ l i hl _
  refine h (MonoidHom.noncommPiCoprod φ hcomm).range _ ⟨(MonoidHom.ofInjective hinj).symm.trans ?_⟩
  exact MulEquiv.trans { (Fintype.equivFin ι).arrowCongr (Equiv.refl (Multiplicative A)) with
      map_mul' := fun _ _ ↦ rfl }
    (MulEquiv.piMultiplicative fun _ ↦ A).symm

/-- An element of prime order gives a copy of `ZMod p`. -/
lemma exists_hom_zmod {p : ℕ} {a : K} (ha : orderOf a = p) :
    ∃ φ : Multiplicative (ZMod p) →* K, Function.Injective φ ∧ ∀ y, ∃ k : ℤ, φ y = a ^ k := by
  let f : {f : ℤ →+ Additive K // f p = 0} := ⟨zmultiplesHom (Additive K) (Additive.ofMul a), by
    have : a ^ p = 1 := ha ▸ pow_orderOf_eq_one a
    simp [← ofMul_pow, this]⟩
  have hf : ∀ m : ℤ, f.1 m = Additive.ofMul (a ^ m) := fun m ↦ by simp [f, ofMul_zpow]
  refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift p f), ?_, ?_⟩
  · intro x y hxy
    refine (ZMod.lift_injective p (f := f)).mpr ?_ (congrArg Additive.ofMul hxy)
    intro m hm
    rw [hf, ofMul_eq_zero, ← orderOf_dvd_iff_zpow_eq_one, ha] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hm
  · intro y
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.toAdd
    refine ⟨k, ?_⟩
    change (ZMod.lift p f y.toAdd).toMul = _
    rw [← hk, ZMod.lift_coe, hf, toMul_ofMul]

/-- An element of infinite order gives a copy of `ℤ`. -/
lemma exists_hom_int {a : K} (ha : ¬ IsOfFinOrder a) :
    ∃ φ : Multiplicative ℤ →* K, Function.Injective φ ∧ ∀ y, ∃ k : ℤ, φ y = a ^ k :=
  ⟨zpowersHom K a, fun x y h ↦ by
    have := injective_zpow_iff_not_isOfFinOrder.mpr ha (by simpa using h)
    simpa using this, fun y ↦ ⟨y.toAdd, by simp⟩⟩

/-- A permutation of prime power order has order at most the number of points. -/
lemma orderOf_perm_le {Y : Type*} [Finite Y] (hY : Nonempty Y) {p e : ℕ} (hp : p.Prime)
    (s : Equiv.Perm Y) (hs : orderOf s = p ^ e) : orderOf s ≤ Nat.card Y := by
  rcases e with - | e
  · rw [hs, pow_zero]
    exact Nat.card_pos
  have hne : s ^ p ^ e ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (pow_pos hp.pos _) (orderOf_dvd_of_pow_eq_one h)
    rw [hs, pow_succ] at this
    have h1 := pow_pos hp.pos e
    nlinarith [hp.two_le]
  obtain ⟨y, hy⟩ : ∃ y, (s ^ p ^ e) y ≠ y := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  have hper : Function.minimalPeriod s y = p ^ (e + 1) := by
    have hdvd : Function.minimalPeriod s y ∣ p ^ (e + 1) := by
      rw [← hs]
      apply Function.IsPeriodicPt.minimalPeriod_dvd
      change (s^[orderOf s]) y = y
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases hj.lt_or_eq with h | h
    · exfalso
      apply hy
      have : Function.IsPeriodicPt s (p ^ e) y := by
        apply (Function.isPeriodicPt_minimalPeriod s y).trans_dvd
        rw [hj']
        exact pow_dvd_pow p (Nat.lt_succ_iff.mp h)
      rw [Equiv.Perm.coe_pow]
      exact this
    · rw [hj', h]
  rw [hs, ← hper]
  have := Nat.card_le_card_of_injective
    (fun i : Fin (Function.minimalPeriod s y) ↦ (s^[i]) y) (by
      intro i j hij
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij))
  simpa using this

section PGroup

variable {p b q : ℕ}

/-- The order and the number of generators of an abelian `p`-group of bounded rank. -/
lemma abelian_bound {B : Type*} [CommGroup B] [Finite B] (hp : p.Prime) (hB : IsPGroup p B)
    (hr : RankLE (ZMod p) B b) (hq : ∀ x : B, orderOf x ≤ q) (hq1 : 1 ≤ q) :
    Nat.card B ≤ q ^ b ∧
      ∃ (ι : Type) (_ : Fintype ι) (s : ι → B), Fintype.card ι ≤ b ∧
        Subgroup.closure (Set.range s) = ⊤ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  have hne : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; lia⟩
  let g : ∀ i, (∀ i, Multiplicative (ZMod (n i))) := fun i ↦
    Pi.mulSingle i (Multiplicative.ofAdd 1)
  have hg : ∀ i, orderOf (g i) = n i := by
    intro i
    simp [g, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hge : ∀ i, orderOf (e.symm (g i)) = n i := fun i ↦ by
    rw [← hg i]
    exact orderOf_injective e.symm.toMonoidHom e.symm.injective _
  have hpn : ∀ i, p ∣ n i := by
    intro i
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hB) (e.symm (g i))
    rw [hge] at hk
    rw [hk]
    apply dvd_pow_self
    rintro rfl
    have := hn i
    simp [hk] at this
  have hord : ∀ i, orderOf (g i ^ (n i / p)) = p := by
    intro i
    have h1 := orderOf_pow_of_dvd (x := g i) (n := n i / p)
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos (n i)) (hpn i)) hp.pos).ne'
      (by rw [hg]; exact Nat.div_dvd_of_dvd (hpn i))
    rw [h1, hg, Nat.div_div_self (hpn i) (NeZero.ne _)]
  choose φ hφ hφ' using fun i ↦ exists_hom_zmod (hord i)
  have hcard : Fintype.card ι ≤ b := by
    refine (hr.of_injective e.symm.toMonoidHom e.symm.injective).card_le
      (G := ∀ i, Multiplicative (ZMod (n i)))
      (fun i ↦ (MonoidHom.mulSingle _ i).comp (Pi.evalMonoidHom _ i)) ?_ id Function.injective_id φ hφ ?_
    · intro x hx
      funext i
      have := congrFun (hx i) i
      simpa using this
    · intro i j hij y
      obtain ⟨k, hk⟩ := hφ' j y
      have hij' : i ≠ j := hij
      simp [hk, g, Pi.mulSingle_eq_of_ne hij']
  refine ⟨?_, ι, inferInstance, fun i ↦ e.symm (g i), hcard, ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    calc ∏ i, Nat.card (Multiplicative (ZMod (n i))) ≤ ∏ _i : ι, q := by
          apply Finset.prod_le_prod
          intro i _
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← hge i]
          exact hq _
      _ = q ^ Fintype.card ι := by simp
      _ ≤ q ^ b := Nat.pow_le_pow_right hq1 hcard
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∏ i, e.symm (g i) ^ ((e x i).toAdd.val) := by
      apply e.injective
      rw [map_prod]
      simp only [map_pow, MulEquiv.apply_symm_apply]
      funext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp only [g, Pi.pow_apply, Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        simp
      · intro i _ hij
        simp [g, Pi.mulSingle_eq_of_ne (Ne.symm hij)]
      · simp
    rw [hx]
    exact Subgroup.prod_mem _ fun i _ ↦
      Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- A finite nilpotent group has an abelian normal subgroup containing its centralizer. -/
lemma exists_normal_centralizer_le (P : Type*) [Group P] [Finite P] [Group.IsNilpotent P] :
    ∃ B : Subgroup P, B.Normal ∧ (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧
      Subgroup.centralizer (B : Set P) ≤ B := by
  let S : Set (Subgroup P) := {B | B.Normal ∧ ∀ x ∈ B, ∀ y ∈ B, x * y = y * x}
  have hS : S.Nonempty := ⟨⊥, inferInstance, by simp⟩
  obtain ⟨B, ⟨hB, hBc⟩, hmax⟩ := (Set.toFinite S).exists_maximal hS
  refine ⟨B, hB, hBc, ?_⟩
  by_contra hle
  have hne : (Subgroup.centralizer (B : Set P)).map (QuotientGroup.mk' B) ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hle
  have hnorm : ((Subgroup.centralizer (B : Set P)).map (QuotientGroup.mk' B)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective B)
  obtain ⟨_, ⟨⟨c, hc, rfl⟩, hz⟩, hz1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hcB : c ∉ B := fun h ↦ hz1 (by simpa using h)
  let B' := (Subgroup.zpowers (QuotientGroup.mk' B c)).comap (QuotientGroup.mk' B)
  have hB'n : B'.Normal := by
    have : (Subgroup.zpowers (QuotientGroup.mk' B c)).Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      have hx' : x ∈ Subgroup.center (P ⧸ B) := (Subgroup.zpowers_le.mpr hz) hx
      rw [Subgroup.mem_center_iff.mp hx' g, mul_inv_cancel_right]
      exact hx
    exact this.comap _
  have hform : ∀ x ∈ B', ∃ k : ℤ, ∃ y ∈ B, x = c ^ k * y := by
    intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨k, (c ^ k)⁻¹ * x, ?_, by group⟩
    rw [← map_zpow] at hk
    exact QuotientGroup.eq.mp hk
  have hcomm : ∀ y ∈ B, Commute c y := fun y hy ↦
    (Subgroup.mem_centralizer_iff.mp hc y hy).symm
  have hB'c : ∀ x ∈ B', ∀ y ∈ B', x * y = y * x := by
    intro x hx y hy
    obtain ⟨k, x, hx', rfl⟩ := hform x hx
    obtain ⟨l, y, hy', rfl⟩ := hform y hy
    have h1 : Commute (c ^ k * x) (c ^ l) :=
      ((Commute.refl c).zpow_zpow k l).mul_left ((hcomm x hx').zpow_left l).symm
    have h2 : Commute (c ^ k * x) y := ((hcomm y hy').zpow_left k).mul_left (hBc x hx' y hy')
    exact h1.mul_right h2
  have hle' : B ≤ B' := fun x hx ↦ by
    change QuotientGroup.mk' B x ∈ Subgroup.zpowers (QuotientGroup.mk' B c)
    rw [show QuotientGroup.mk' B x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  exact hcB (hmax ⟨hB'n, hB'c⟩ hle' (Subgroup.mem_zpowers (QuotientGroup.mk' B c)))

/-- The order of a `p`-group of bounded rank and bounded exponent. -/
lemma pGroup_bound {P : Type*} [Group P] [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hr : RankLE (ZMod p) P b) (hq : ∀ x : P, orderOf x ≤ q) (hq1 : 1 ≤ q) :
    Nat.card P ≤ q ^ (b * (b + 1)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  obtain ⟨B, hB, hBc, hcent⟩ := exists_normal_centralizer_le P
  let _ : CommGroup B :=
    { (inferInstance : Group B) with mul_comm := fun x y ↦ Subtype.ext (hBc x x.2 y y.2) }
  obtain ⟨hcard, ι, _, s, hι, hs⟩ := abelian_bound (B := B) hp (hP.to_subgroup B)
    (hr.of_injective B.subtype B.subtype_injective)
    (fun x ↦ by rw [← Subgroup.orderOf_coe]; exact hq _) hq1
  let ψ : P → (ι → B) := fun g i ↦ MulAut.conjNormal g (s i)
  have hfib : ∀ g h : P, ψ g = ψ h → g⁻¹ * h ∈ B := by
    intro g h hgh
    apply hcent
    have h1 : ∀ x : B, MulAut.conjNormal (g⁻¹ * h) x = x := by
      have : (MulAut.conjNormal (g⁻¹ * h) : MulAut B).toMonoidHom = MonoidHom.id B := by
        apply MonoidHom.eq_of_eqOn_dense hs
        rintro _ ⟨i, rfl⟩
        have := congrFun hgh i
        simp only [ψ] at this
        simp only [map_mul, map_inv, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          MulAut.mul_apply, MonoidHom.id_apply, ← this, MulAut.inv_apply_self]
      exact fun x ↦ DFunLike.congr_fun this x
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have := congrArg Subtype.val (h1 ⟨x, hx⟩)
    rw [MulAut.conjNormal_apply] at this
    simp only at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  have hP' : Nat.card P ≤ Nat.card ((ι → B) × B) := by
    let σ : (ι → B) → P := Function.invFun ψ
    have hσ : ∀ g, ψ (σ (ψ g)) = ψ g := fun g ↦ Function.invFun_eq ⟨g, rfl⟩
    refine Nat.card_le_card_of_injective
      (fun g ↦ (ψ g, ⟨(σ (ψ g))⁻¹ * g, hfib _ _ (hσ g)⟩)) ?_
    intro g h hgh
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hgh
    obtain ⟨h1, h2⟩ := hgh
    rw [h1] at h2
    exact mul_left_cancel h2
  refine hP'.trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  calc Nat.card B ^ Fintype.card ι * Nat.card B
      ≤ (q ^ b) ^ b * q ^ b := by
        refine Nat.mul_le_mul ?_ hcard
        exact (Nat.pow_le_pow_left hcard _).trans
          (Nat.pow_le_pow_right (Nat.pow_pos hq1) hι)
    _ = q ^ (b * (b + 1)) := by ring

/-- The order of a finite permutation group of bounded rank. -/
lemma card_le_of_perm {L Y : Type*} [Group L] [Finite Y] [Nonempty Y] {d : ℕ}
    (ψ : L →* Equiv.Perm Y) (hψ : Function.Injective ψ)
    (hr : ∀ p : ℕ, p.Prime → RankLE (ZMod p) L b)
    (hd : ∀ p : ℕ, p.Prime → ∀ x : L, orderOf x = p → p ≤ d) :
    Nat.card L ≤ (Nat.card Y ^ (b * (b + 1))) ^ d := by
  classical
  have : Finite L := Finite.of_injective ψ hψ
  have hY1 : 1 ≤ Nat.card Y := Nat.card_pos
  have hprime : (Nat.card L).primeFactors ⊆ Finset.Icc 1 d := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp'⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := L) p (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_Icc.mpr ⟨hp'.one_le, hd p hp' x hx⟩
  have hsyl : ∀ p ∈ (Nat.card L).primeFactors,
      p ^ (Nat.card L).factorization p ≤ Nat.card Y ^ (b * (b + 1)) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp'⟩
    let P : Sylow p L := default
    rw [← P.card_eq_multiplicity]
    refine pGroup_bound hp' P.isPGroup
      ((hr p hp').of_injective (P : Subgroup L).subtype (Subgroup.subtype_injective _)) ?_ hY1
    intro x
    obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp P.isPGroup) x
    have hx : orderOf (ψ (x : L)) = orderOf x := by
      rw [orderOf_injective ψ hψ, Subgroup.orderOf_coe]
    rw [← hx]
    exact orderOf_perm_le inferInstance hp' _ (hx.trans he)
  calc Nat.card L = ∏ p ∈ (Nat.card L).primeFactors, p ^ (Nat.card L).factorization p :=
        (Nat.prod_factorization_pow_eq_self Nat.card_pos.ne').symm
    _ ≤ ∏ _p ∈ (Nat.card L).primeFactors, Nat.card Y ^ (b * (b + 1)) :=
        Finset.prod_le_prod hsyl
    _ = (Nat.card Y ^ (b * (b + 1))) ^ (Nat.card L).primeFactors.card := by simp
    _ ≤ (Nat.card Y ^ (b * (b + 1))) ^ d := by
        apply Nat.pow_le_pow_right (Nat.pow_pos hY1)
        simpa using Finset.card_le_card hprime

end PGroup

end ContractingRanks
