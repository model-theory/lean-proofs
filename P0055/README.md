# A definably amenable NIP group that is not an extension of an fsg group by a dfg group

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main results of the paper

> *A definably amenable NIP group that is not an extension of an fsg group by a dfg group*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0055/>.

These are Theorem 1.4, also for all expansions of the structure, and the first statement of Corollary 1.5. **The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $U$ be a monster model of an NIP theory, and let $G$ be a group that is definable in $U$. The group $G$ is *definably amenable* if there is a finitely additive probability measure on its definable subsets that is invariant under left translation. There are two extreme kinds of such groups.

* $G$ is a *dfg group* (definable f-generics) if there are a global type $p$ on $G$ and a small model $M_0$ such that all left translates of $p$ are definable over $M_0$.
* $G$ is an *fsg group* (finitely satisfiable generics) if there are a global type $p$ on $G$ and a small model $M_0$ such that all left translates of $p$ are finitely satisfiable in $M_0$.

In the theory of the ordered field of real numbers, for example, the additive group is a dfg group and the circle is an fsg group. A. Pillay and N. Yao ([arXiv:1504.00875v1](https://arxiv.org/abs/1504.00875v1), Question 1.19) asked for a structure theorem for definably amenable groups in distal theories, which are special NIP theories, and as an example, whether every such group is an extension of an fsg group by a dfg group. N. Yao and Z. Zhang ([arXiv:2310.20110v1](https://arxiv.org/abs/2310.20110v1), Conjecture 1.9) state this for all NIP theories, as a conjecture of Pillay and Yao: *Any definably amenable NIP group is an extension of an fsg group by a dfg group.* In other words, a definably amenable group $G$ has a definable normal subgroup $H$ such that $H$ is a dfg group and $G/H$ is an fsg group.

This is true for definably connected groups that are definable in o-minimal expansions of real closed fields ([A. Conversano and A. Pillay](https://arxiv.org/abs/1101.5705v1)), for groups that are definable in $`p`$-adically closed fields ([W. Johnson and N. Yao](https://arxiv.org/abs/2206.14364v2) for abelian groups, [A. Pillay, N. Yao and Z. Zhang](https://arxiv.org/abs/2601.20565v2) in general) and in $`P`$-minimal fields with definable Skolem functions ([Z. Zhang](https://arxiv.org/abs/2612.36036v1)). It is also true for groups of dp-rank one ([A. Chernikov, A. Pillay and P. Simon](https://arxiv.org/abs/1307.4794v2), Proposition 5.7). In general it is false.

**The structure.** Let $V=\mathbb{Q}^2$, and define two homomorphisms from $V$ to $\mathbb{R}$ by

$$\lambda(r,s) = r + s\sqrt2, \qquad \mu(r,s) = r\sqrt2 + s\sqrt3 .$$

Both are injective, and so is the map $v \mapsto \mu(v)+\mathbb{Z}$ from $V$ to the circle $\mathbb{R}/\mathbb{Z}$. Let $v < w$ if $\lambda(v) < \lambda(w)$. Let $C(u,v,w)$ hold if the points $\mu(u)+\mathbb{Z}$, $\mu(v)+\mathbb{Z}$ and $\mu(w)+\mathbb{Z}$ of the circle are distinct and if, on the way around the circle in the positive direction that starts at the first point, one meets the second point before the third. So the linear order $<$ comes from the line, and the cyclic order $C$ comes from the circle. Let $M$ be the structure $(V,+,<,C)$.

**Theorem 1.4.** Let $T$ be the theory of $M$, and let $G$ be the additive group of a monster model of $T$.

1. The theory $T$ is distal, in particular it is NIP, and it has dp-rank $2$.
2. The group $G$ is definably amenable.
3. No definable subgroup $H \ne 0$ of $G$ is a dfg group or an fsg group.

Statements 2 and 3 hold more generally if $T$ is the theory of an arbitrary expansion of $M$.

So **the conjecture is false**: if $H$ were a definable normal subgroup of $G$ as in the conjecture, then $H = 0$ by statement 3, and then $G$ itself would be an fsg group, which contradicts statement 3 for the subgroup $G$. This is the first statement of Corollary 1.5. Because $T$ is distal, the answer to the question of Pillay and Yao is no as well. Moreover there is no chain $0 = G_0 < G_1 < \dots < G_n = G$ of definable subgroups in which every factor is a dfg group or an fsg group, because $G_1$ would be a definable subgroup of one of the two kinds.

In Lean a monster model is a $`\kappa`$-saturated and strongly $`\kappa`$-homogeneous model, and *small* means fewer than $\kappa$ elements. The conventions on $\kappa$ differ; the theorems hold for every uncountable cardinal $\kappa$ that is larger than the language, and statements 2 and 3 for all $`\kappa`$-saturated models.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Section 1: monster models, NIP theories | `Language.IsSaturated`, `Language.IsMonster`, `Formula.HasIndependencePropertyAt`, `Theory.HasIndependenceProperty`, `Theory.IsNIP` |
| Section 1: global types | `P0055.GlobalCompleteType`, `P0055.GlobalCompleteType.Contains` |
| Definition 1.1(i): definably amenable groups | `P0055.IsDefinableSubset`, `P0055.IsDefinableGroup`, `P0055.IsDefinablyAmenable` |
| Definition 1.1(ii) and (iii): fsg groups and dfg groups | `P0055.SubgroupFsg`, `P0055.QuotientFsg`, `P0055.SubgroupDfg` |
| Section 1: the structure $(V,+,<,C)$ | `P0055.toLine`, `P0055.toCircle`, `P0055.CycFunc`, `P0055.CycRel`, `P0055.cycLang`, `P0055.cycStructure` |
| Fact 4.6: distal theories | `Language.IsIndiscernibleSeq`, `Theory.IsDistal` |
| Section 4, before Proposition 4.8: the dp-rank | `Language.HasIctPattern`, `Theory.DpRankGE`, `Theory.HasDpRank` |
| **Theorem 1.4(i)** | **`P0055.isDistal_and_hasDpRank_two`** |
| **Theorem 1.4(ii) and (iii), for all expansions of the structure** | **`P0055.expansion_group_without_dfg_fsg_subgroups`** |
| **Corollary 1.5, first statement: Conjecture 1.2 is false** | **`P0055.not_forall_exists_dfg_subgroup_fsg_quotient`** |
| **After Corollary 1.5: the question of Pillay and Yao; the conjecture is false for distal theories** | **`P0055.not_forall_isDistal_exists_dfg_subgroup_fsg_quotient`** |
| Theorem 1.4(ii) and (iii), with NIP from (i), as an existence statement | `P0055.exists_abelian_group_without_dfg_fsg_subgroups` |

The definition of distal theories is the characterization of P. Simon, *Distal and non-distal NIP theories*, [arXiv:1103.2239v2](https://arxiv.org/abs/1103.2239v2), Lemma 2.7, which the paper uses as well. The dp-rank is defined as by I. Kaplan, A. Onshuus and A. Usvyatsov, *Additivity of the dp-rank*, [arXiv:1109.1601v2](https://arxiv.org/abs/1109.1601v2), Definition 2.4 and Lemma 2.5. Being a dfg group and being an fsg group are stated for a definable subgroup, and being an fsg group also for the quotient by a definable normal subgroup. These definitions are those of Yao and Zhang; they stand in [`Formalized/P0055/Source.lean`](../Formalized/P0055/Source.lean), except for `P0055.SubgroupFsg`, which is defined in [`Solution.lean`](Solution.lean).

## The proof in Lean

The main file is [`Formalized/P0055.lean`](../Formalized/P0055.lean); the names below are files in `Formalized`. Let $\theta(v)$ be the fractional part of $\mu(v)$, which is the position of the point $\mu(v)+\mathbb{Z}$ on the circle, and let $A$ be the set of all $v$ with $\theta(v) < \frac12$, one half of the circle. It is definable in $M$, because $v \in A$ if and only if $v = 0$ or $C(0, v, v+v)$.

* **The definable sets** (`P0055/SignSets`, `P0055/Comparison`, `P0055/Elimination`, `P0055/QE`, `P0055/Definable`). Every formula defines a Boolean combination of linear inequalities between values of $\lambda$ and of linear inequalities between values of $\theta$. This is proved by the elimination of one variable after the other. Conversely, these inequalities are definable: a sum of values of $\theta$ has the form $\theta(t) + e$, where $t$ is a definable function of the variables and $e$ is an integer that takes only finitely many values, each of them on a definable set.
* **The theory is NIP** (`P0055/NIP`, `P0055/Distal`). For $n$ parameter tuples the number of the sets that a formula cuts out is bounded by a polynomial in $n$.
* **The theory is distal** (`Common/Distal`, `P0055/Distal`, `P0055/CyclicStructure`). The truth value of a formula $\varphi(x; y)$ is determined by the signs of finitely many numbers $F(x) + E(y)$, and the relations $F(x) < F(x')$ are definable. Hence along an indiscernible sequence each $F$ is strictly increasing, strictly decreasing or constant. So if $F(x) + E(y)$ has the same sign for one member of the sequence before $b$ and for one after $b$, then it also has this sign for $b$.
* **The dp-rank is** $2$ (`Common/IctPattern`, `P0055/DpRank`). Intervals on the line and intervals on the circle can be prescribed independently of each other, and this gives a pattern of depth $2$. A pattern of depth $3$ with $n$ places in each row would give $n^3$ patterns of truth values. But the truth values depend only on the position of a point of the line and the position of a point of the circle with respect to at most $Kn$ points each, and so there are at most $(2Kn+1)^2$ of them.
* **Definable amenability** (`Common/DefinablyAmenable`). The group is abelian, and so it is amenable as a discrete group.
* **No subgroup** $H \ne 0$ **is a dfg group** (`P0055/Circle`, `P0055/Subgroups`). Every nontrivial definable subgroup $H$ contains an element $t$ such that for every $x$ at least one of the points $x$, $x+t$, $x+2t$ lies in $A$ and at least one does not. Let $p$ be a type on $H$ whose translates are definable, and let $D$ be the set of all $u$ such that the formula $x+u \in A$ belongs to $p$. Then no element of $H$ except for $0$ satisfies $D+t=D$. So the translates of $D$ by the elements of $H$ are pairwise different. If all of them were definable over a small model $M_0$, then $H$ would be small. But an infinite definable set in a $`\kappa`$-saturated model has at least $\kappa$ elements.
* **No subgroup** $H \ne 0$ **is an fsg group** (`P0055/Subgroups`). By saturation $H$ has an element $a$ that is larger than all elements of $H$ with coordinates in $M_0$, and than their inverses. Let $p$ be a type on $H$. If $p$ contains $x \ge 0$, then its translate by $a$ contains $x \ge a$; otherwise its translate by $-a$ contains $x < -a$. No element of $H$ with coordinates in $M_0$ satisfies one of these formulas.
* **All expansions** (`P0055/ExpansionModels`, `P0055/Expansions`). The last two arguments use only the following: in the models of the theory the symbols define an ordered abelian group, and the definable subgroups contain elements $t$ as above. This is true in $V$ for all subgroups, and for the models it is expressed by sentences, one for each formula that can define a subgroup.
* **The statements** ([`Formalized/P0055/Source.lean`](../Formalized/P0055/Source.lean), [`Solution.lean`](Solution.lean)). In the library, definable groups and their quotients are given by a definable set of tuples together with a map onto the group, and types by the definable sets that belong to them. These two files prove that this agrees with the definitions in `Challenge.lean`.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Quantifier elimination | for formulas | for sets: the class of the Boolean combinations of inequalities is closed under projections. This is proved at the same time for the structure $(V,+,<,C)$ and for the one with the set $A$ in place of $C$ |
| The inequalities between values of $\theta$ | contain $\theta(x_i/N)$ with a common denominator $N$ | contain $\theta$ of arbitrary rational linear combinations of the variables |
| The theory is distal | the step from $V$ to the monster model is made by a sentence for each inequality | there is a general criterion for the theory of a structure, which speaks only about tuples in this structure and about finitely many formulas at a time |
| The dp-rank is at most $2$ | the positions of a point with respect to finitely many real numbers are counted | these positions are determined by two integers, which are sums of signs |
| Definable amenability of abelian groups | cited | proved from a theorem on amenable groups in TauCeti |

Not formalized: the second statement of Corollary 1.5, on chains of subgroups, which follows from Theorem 1.4 as explained above; Remark 1.3, by which the condition in the question of Pillay and Yao, that $H$ has a definable global f-generic type, is the same in NIP theories as that $H$ is a dfg group; Proposition 5.1, by which $0$ and $G$ are the only definable subgroups if $T$ is the theory of $M$ itself; and the other remarks in Section 5.

The files `DefinableGroupFinite` and `DefinableGroupInfinite` in `Formalized/Common` test the definitions: finite definable groups are both dfg groups and fsg groups, and there are infinite dfg groups and infinite fsg groups. The theorem `P0055.conclusion_holds` gives infinite groups for which the conclusion of the conjecture is true. By `Formalized/Common/DistalExample.lean` the theory of an infinite set without further structure is not distal. In `Formalized/Common/Distal.lean` it is proved that distal theories have the property by which Simon defines distal sequences (Definition 2.1 in the paper of Simon), and in `Formalized/Common/IctPattern.lean` that the dp-rank is at least $1$ if and only if the theory has an infinite model.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0. The definition of saturated structures in `Challenge.lean` is taken from TauCeti, and that of indiscernible sequences from PaperLib.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
