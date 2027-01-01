module

public import ContractingGroups.Ranks.Growth

/-!
# Contracting groups with bounded abelian ranks are virtually nilpotent
-/

public section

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
    Group.IsVirtuallyNilpotent G :=
  gromov G (ContractingRanks.hasPolynomialGrowth hself hcontr hranks)
