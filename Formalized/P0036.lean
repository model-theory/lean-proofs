module

public import Formalized.P0036.Defs
public import Formalized.P0036.Rank
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Formalized.Common.OmegaStable.Stable
import Formalized.Common.OmegaStable.Supersimple
import Formalized.P0036.Failure

/-!
# P0036: The canonical base property

**Question.** Let `T` be a stable theory of finite U-rank, and work in `T^eq` over any set of
parameters. Suppose that `tp(a/b)` is stationary and that `b` is its canonical base. Must `tp(b/a)`
be almost internal to the family of types of U-rank one?

If this is always true, then `T` has the *canonical base property*. R. Moosa and A. Pillay (*On
canonical bases and internality criteria*, Illinois J. Math. 52 (2008), 901–917, arXiv:0705.4078)
report the conjecture that all these theories have it.

**Answer.** No. This is a theorem of E. Hrushovski, D. Palacín and A. Pillay, *On the canonical
base property*, Selecta Math. 19 (2013), 865–877, arXiv:1205.5981, Theorem 3.6. The example of this
file is due to M. Loesch and D. Palacín, *Rings of finite Morley rank without the canonical base
property*, J. Math. Log. 25 (2025), 2450016, arXiv:2306.09167, Corollary 4.3 and the remark after
it: it is the theory of the ring `ℂ[x]/(x²)`, which is the ring `ℂ[ε]` of dual numbers. That this
theory is categorical in all uncountable cardinals is a theorem of K.-P. Podewski and J. Reineke,
*An ω₁-categorical ring which is not almost strongly minimal*, J. Symb. Logic 39 (1974), 665–668.

* `P0036.dualNumberTheory`: the theory of this ring in the language of rings.
* `P0036.answer`: this theory is stable, and even ω-stable and categorical in all uncountable
  cardinals. Some number bounds the U-rank of all elements. The theory does not have the canonical
  base property.
* `P0036.not_forall_hasCanonicalBaseProperty`: so the answer to the question is negative.

## The definitions

They are in `Formalized.P0036.Defs` and follow Section 1 of the paper of Hrushovski, Palacín and
Pillay. In particular `a` and `b` are finite tuples of imaginaries of a monster model, and
`P0036.HasCanonicalBaseProperty` says that the property holds over all small sets of parameters. The
proof shows that it fails already without parameters.

## The proof

It uses only automorphisms. The automorphisms that are given by derivations are those of the two
papers, but the argument is not the one of the papers, which use ranks and definable sets.

1. *The models* (`Formalized.P0036.Models`). Every model of the theory is a ring `K[ε]`, where `K`
   is an algebraically closed field of characteristic zero. We take a monster model `K[ε]`.
2. *Automorphisms* (`Formalized.P0036.DualNumber`). Each derivation `d` of `K` gives the
   automorphism `σ_d : x + yε ↦ x + (y + d(x))ε` of `K[ε]`. If `d` vanishes on a subfield `k`, then
   `σ_d` fixes all elements of `k[ε]`.
3. *Elements of rank one* (`Formalized.P0036.RankOne`). Let `k` be a small algebraically closed
   subfield, and let `c` be an imaginary whose type over `k[ε]` has U-rank at most `1`. Then
   `σ_d(c) = c` for every derivation `d` that vanishes on `k`. Otherwise we find a larger field `k₁`
   and an element `t` such that some derivation over `k₁` moves `c`, but the derivations over `k₁`
   that vanish at `t` do not. Then the type of `c` over `k₁[ε]` and the residue of `t` forks over
   `k₁[ε]`, and `c` is not algebraic over this larger set. So the rank over `k₁[ε]` is at least `2`.
   The library has the notion of independence for hyperimaginaries. In
   `Formalized.P0036.Imaginaries` it is shown that this is the same for imaginaries.
4. *The example* (`Formalized.P0036.Example`, `Formalized.P0036.Failure`). Let `x`, `y` and `a` be
   algebraically independent elements of `K`, and let `b = y - a x`. The type of the point `(x, y)`
   over the coefficients `(a, b)` of the line `Y = a X + b` is stationary, and `(a, b)` is its
   canonical base. Suppose that the type of `(a, b)` over `(x, y)` were almost internal to the types
   of rank one. Then `a` would be algebraic over a small set `S` and finitely many elements of rank
   at most `1` over `S`, where `S` is independent from `(a, b)` over `(x, y)`. We can assume that
   the automorphisms over `k[ε]` fix `S`, for a small algebraically closed subfield `k` that does
   not contain the residue of `a`. Let `d` be a derivation that vanishes on `k` and maps this
   residue to `1`. By step 3 the automorphisms that belong to the multiples of `d` fix `S` and these
   elements, but they map `a` to infinitely many elements.
5. *Stability and rank* (`Formalized.P0036.Rank`). Over `k[ε]`, for a countable algebraically closed
   subfield `k`, there are only countably many orbits of elements. The rank is bounded because the
   elements with a given residue form a set of rank one.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring TrivSqZeroExt

namespace P0036

/-- The theory of the ring `ℂ[ε]` does not have the canonical base property. -/
theorem not_hasCanonicalBaseProperty_dualNumberTheory :
    ¬ HasCanonicalBaseProperty dualNumberTheory := by
  intro h
  have : DualNumber ℂ ⊨ dualNumberTheory :=
    inferInstanceAs (DualNumber ℂ ⊨ Language.ring.completeTheory (DualNumber ℂ))
  have : Infinite (Theory.ModelType.of dualNumberTheory (DualNumber ℂ)) :=
    Infinite.of_injective (inl : ℂ → DualNumber ℂ) inl_injective
  obtain ⟨𝕄, _, h𝕄⟩ := Theory.exists_isMonster_univ (.of dualNumberTheory (DualNumber ℂ))
  -- the monster model is a ring of dual numbers
  obtain ⟨K, _, _, _, ⟨E⟩⟩ := exists_equiv_of_model 𝕄
  have : DualNumber K ⊨ dualNumberTheory := StrongHomClass.theory_model E
  have hK : Language.ring.IsMonster Cardinal.univ.{0, 1} (DualNumber K) := h𝕄.of_equiv E
  have := hK.bigMonster
  obtain ⟨a, b, ha, hb, hst, hni⟩ := exists_isStationaryWithBase_not_isAlmostInternal K
  have h₁ : IsAlmostInternal b (∅ ∪ a) :=
    h (.of dualNumberTheory (DualNumber K)) hK ∅ a b inferInstance ha hb hst
  rw [Set.empty_union] at h₁
  exact hni h₁

/-- **Answer to P0036.** The theory of the ring `ℂ[ε] = ℂ[x]/(x²)` is stable. It is even ω-stable
and categorical in all uncountable cardinals. Some number bounds the U-rank of all elements of its
models. It does not have the canonical base property. This example is due to M. Loesch and
D. Palacín. E. Hrushovski, D. Palacín and A. Pillay gave an example of another kind. -/
theorem answer : dualNumberTheory.IsComplete ∧ dualNumberTheory.IsStable ∧
    dualNumberTheory.IsOmegaStable ∧
    (∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.Categorical dualNumberTheory) ∧
    dualNumberTheory.HasBoundedSURank ∧ ¬ HasCanonicalBaseProperty dualNumberTheory :=
  ⟨Language.completeTheory.isComplete _ _, isOmegaStable_dualNumberTheory.isStable,
    isOmegaStable_dualNumberTheory, fun _ => categorical_dualNumberTheory,
    hasBoundedSURank_dualNumberTheory, not_hasCanonicalBaseProperty_dualNumberTheory⟩

/-- **The answer to the question is negative.** Not every complete stable theory of finite U-rank
has the canonical base property. Here "finite U-rank" means that some number bounds the U-rank of
all elements. Then the types of all finite tuples have finite U-rank. -/
theorem not_forall_hasCanonicalBaseProperty :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsStable → T.HasBoundedSURank →
      HasCanonicalBaseProperty T := fun h =>
  not_hasCanonicalBaseProperty_dualNumberTheory
    (h _ dualNumberTheory answer.1 answer.2.1 hasBoundedSURank_dualNumberTheory)

end P0036
