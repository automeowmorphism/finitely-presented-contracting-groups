module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Nilpotent

/-!
# Contracting self-similar group actions

We consider actions on the tree of finite words over an alphabet `X`.
The first level consists of the one-letter words `[x]` for `x : X`.
-/

@[expose] public section

namespace MulAction

variable (G : Type*) (X : Type*) [Group G] [MulAction G (List X)]

/-- An action is self-similar if each letter is sent to a letter
and the action on the remaining word is given by a group element. -/
def IsSelfSimilar : Prop :=
  ∀ (g : G) (x : X), ∃ h : G, ∃ y : X, ∀ w : List X,
    g • (x :: w) = y :: (h • w)

variable {G X}

/-- `h` is a section of `g` at the word `v`. It is unique if the action is faithful. -/
def IsSectionAt (g : G) (v : List X) (h : G) : Prop :=
  ∀ w : List X, g • (v ++ w) = (g • v) ++ (h • w)

variable (G X)

/-- An action is contracting if all sufficiently deep sections of each
group element belong to a single finite set. -/
def IsContracting : Prop :=
  ∃ N : Set G, N.Finite ∧
    ∀ g : G, ∃ k : ℕ, ∀ v : List X, k ≤ v.length →
      ∃ h ∈ N, IsSectionAt g v h

/-- An action is self-replicating if it is transitive on the first level
and every group element occurs as a section at some fixed letter
of an element stabilizing that letter. -/
def IsSelfReplicating : Prop :=
  (∀ x y : X, ∃ g : G, g • [x] = [y]) ∧
    ∃ x : X, ∀ h : G, ∃ g ∈ MulAction.stabilizer G [x],
      IsSectionAt g [x] h

end MulAction

/-!
# Growth and ranks of abelian subgroups

The definitions used in the statement of the main theorem.
-/

namespace Group

open scoped Pointwise

universe u

/-- A group has polynomial growth if it has a finite generating set `S`,
closed under inverses and containing `1`, such that the size of the
balls `S ^ n` is bounded by a polynomial in `n`. -/
def HasPolynomialGrowth (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ 1 ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
    ∃ C d : ℕ, ∀ n : ℕ, (S ^ n).Finite ∧ (S ^ n).ncard ≤ C * (n + 1) ^ d

/-- Gromov's theorem (1981): every finitely generated group of
polynomial growth is virtually nilpotent. -/
def GromovTheorem : Prop :=
  ∀ (G : Type u) [Group G] [Group.FG G],
    HasPolynomialGrowth G → Group.IsVirtuallyNilpotent G

/-- There is a common bound for the ranks of all free abelian subgroups
and of all elementary abelian `p`-subgroups, for all primes `p`. -/
def HasBoundedAbelianRanks (G : Type*) [Group G] : Prop :=
  ∃ b : ℕ,
    (∀ (H : Subgroup G) (n : ℕ),
      Nonempty (H ≃* Multiplicative (Fin n → ℤ)) → n ≤ b) ∧
    ∀ p : ℕ, p.Prime → ∀ (H : Subgroup G) (n : ℕ),
      Nonempty (H ≃* Multiplicative (Fin n → ZMod p)) → n ≤ b

end Group

/-- There exists a finitely presented group that is not virtually nilpotent
and admits a faithful, contracting, self-similar, self-replicating action
on the tree of finite words over a finite alphabet. -/
theorem exists_contracting_self_similar_group :
    ∃ X : Type, Finite X ∧
      ∃ (G : Type) (_ : Group G) (_ : MulAction G (List X)),
        FaithfulSMul G (List X) ∧
        MulAction.IsSelfSimilar G X ∧
        MulAction.IsContracting G X ∧
        Group.IsFinitelyPresented G ∧
        ¬ Group.IsVirtuallyNilpotent G ∧
        MulAction.IsSelfReplicating G X := by
  sorry

universe u

/-- A finitely generated group with a faithful, contracting, self-similar
action on the tree of finite words over a finite alphabet, whose free
abelian and elementary abelian subgroups have bounded rank, is virtually
nilpotent. The proof assumes Gromov's theorem on polynomial growth. -/
theorem isVirtuallyNilpotent_of_isContracting
    (gromov : Group.GromovTheorem.{u})
    {G : Type u} [Group G] [Group.FG G]
    {X : Type*} [Finite X] [MulAction G (List X)] [FaithfulSMul G (List X)]
    (hself : MulAction.IsSelfSimilar G X)
    (hcontr : MulAction.IsContracting G X)
    (hranks : Group.HasBoundedAbelianRanks G) :
    Group.IsVirtuallyNilpotent G := by
  sorry
