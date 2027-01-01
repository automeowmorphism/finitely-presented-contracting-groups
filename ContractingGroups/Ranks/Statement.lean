module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import ContractingGroups.Defs

/-!
# Growth and ranks of abelian subgroups

The definitions used in the statement of the main theorem.
-/

@[expose] public section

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
