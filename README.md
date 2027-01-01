# A finitely presented contracting group that is not virtually nilpotent

[Hexagon publication](https://hexagonmath.org/2701.00806) · [Paper](paper.pdf) · [Lean statements](Challenge.lean) · [Lean proof](ContractingGroups)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Question** (V. Nekrashevych, [slides of a talk in 2013](https://people.tamu.edu/~nekrash/talks/durham.pdf), p. 22): "When are contracting groups finitely presented? (Conjecturally, only when they are virtually nilpotent.)"

**Answer to the part in brackets:** There is a finitely presented contracting group that is not virtually nilpotent. This is the theorem `exists_contracting_self_similar_group`. We do not know in general which contracting groups are finitely presented.

## Details

- **Terms:** a group is contracting here if it has a faithful self-similar action on the finite words over a finite alphabet such that one finite set contains all sufficiently deep sections of every element. The paper and the Lean file have the precise definitions.
- **The group:** F₃[t, 1/t, 1/(t+1)] ⋊ ℤ², where ℤ² acts by multiplication by t and t + 1. The alphabet has 27 letters.
- **Known before:** the group, that it is finitely presented, and its action. The group is an analogue of [Baumslag's metabelian group](https://www.ams.org/proc/1972-035-01/S0002-9939-1972-0299662-4/), and was studied by [Bartholdi, Neuhauser and Woess](https://arxiv.org/abs/math/0601417) and by [Kassabov and Riley](https://arxiv.org/abs/1008.1966). The action is due to [Kochloukova and Sidki](https://arxiv.org/abs/1710.04745). For Lie algebras, [Futorny, Kochloukova and Sidki](https://arxiv.org/abs/1801.03005) already had finitely presented contracting examples of a similar kind.
- **New, as far as we know:** that the action is contracting, and so the answer above. We searched arXiv, Zenodo, zbMATH, GitHub, Semantic Scholar and the web, but not MathSciNet or Google Scholar.
- **A second theorem:** a finitely generated contracting group is virtually nilpotent if the ranks of its free abelian and elementary abelian subgroups are bounded. The Lean proof assumes [Gromov's theorem](https://www.numdam.org/item/PMIHES_1981__53__53_0) on groups of polynomial growth. That theorem has a Lean proof by Aaron Hill, [`FormalConjecturesCheck.gromov_forward`](https://github.com/Aaron1011/gromov/blob/8db79f13cf211b570e3116301d91379fbc01cf3e/Gromov/FormalConjecturesCheck.lean#L152), which we have not built or checked.
- **Written by:** GPT-6.3 Astra found a contracting action of this group and the proof of the second theorem, and wrote the Lean statements. Claude Opus 5.6 noticed that the known action is contracting too, and wrote the Lean proofs and the paper. Not peer reviewed.

## Checking the Lean proof

[`Challenge.lean`](Challenge.lean) holds only the statements and the definitions they use, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
