module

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
