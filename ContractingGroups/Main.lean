module

public import ContractingGroups.Faithful
public import ContractingGroups.Nilpotent
public import ContractingGroups.Presentation

/-!
# A finitely presented contracting group that is not virtually nilpotent
-/

public section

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
        MulAction.IsSelfReplicating G X :=
  ⟨ContractingGroups.Letter, inferInstance, ContractingGroups.Grp, inferInstance, inferInstance,
    inferInstance, ContractingGroups.isSelfSimilar, ContractingGroups.isContracting,
    ContractingGroups.isFinitelyPresented, ContractingGroups.not_isVirtuallyNilpotent,
    ContractingGroups.isSelfReplicating⟩
