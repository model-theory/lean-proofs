module

public import Formalized.P0057.Factor
public import Formalized.P0057.Flows

/-!
# P0057: the Ellis group of a definably amenable NIP group

Let `T` be an NIP theory with a monster model `U`, let `X` be a definable group in `U`, and let `M`
be a small elementary substructure of `U` over which `X` is defined. The group `X(M)` acts on the
space of the external types on `X` over `M`, that is, of the complete types over the structure `M`
in which all externally definable sets are added. This space is a semigroup `(S, *)`. Let `F` be a
minimal flow in it and `e` an idempotent of `F`. Then `eF = {e * q | q ∈ F}` is a group, the *Ellis
group*. The map that sends the type of an element `g` of `X` to the coset `gX⁰⁰` is a homomorphism
from `eF` onto `X/X⁰⁰`. A. Chernikov, A. Pillay and P. Simon, *External definability and groups in
NIP theories*, arXiv:1307.4794, Section 5.3, conjectured that it is an isomorphism if `X` is
definably amenable. They gave this form to a suggestion of L. Newelski, *Topological dynamics of
definable group actions*, J. Symb. Log. 74 (2009).

**The answer is yes** (`P0057.answer`). This is a theorem of A. Chernikov and P. Simon, *Definably
amenable NIP groups*, arXiv:1502.04365, Theorem 5.7. So, up to isomorphism, the Ellis group does not
depend on `M`, `F` and `e`.

The definitions are in `Formalized.P0057.Defs`. Three more theorems show that no part of the
statement is empty.

* `P0057.exists_realizes_and_isProduct`: every external type is realized by an element of `X`, and
  any two external types have exactly one product.
* `P0057.exists_isMinimalFlow_and_isProduct_self`: there is a minimal flow, and every minimal flow
  contains an idempotent.
* `P0057.isTypeDefinable_connectedComponent`: the group `X⁰⁰`, which is defined as the intersection
  of all type-definable subgroups of bounded index, is itself type-definable and of bounded index.

## The proof

The proof differs from the one of Chernikov and Simon. Both use a type `p` on `X` all of whose left
translates are invariant over `M`, the theorem of E. Hrushovski and A. Pillay that its stabilizer is
`X⁰⁰`, the finite alternation of NIP formulas on a Morley sequence of `p`, and an external type `r`
that gives the same product with two elements `p₁`, `p₂` of the Ellis group over the same coset: in
the source `r p₁ = r p₂`, and here `r p₁ p₀ = r p₂ p₀` for a fixed external type `p₀`. In the source
`p` is a type over the Shelah expansion of `M`, and the topology of the compact group `X/X⁰⁰` and
the notion of Baire category give `r`. Here the expansion and this topology are not used. There are
the following steps.

1. `Formalized.P0057.Measure`, `Formalized.P0057.GenericType`: the type `p` exists. From an
   invariant measure one gets, by NIP, a second one for which a finite tuple of parameters decides
   almost everything. Then compactness gives `p`.
2. `Formalized.P0057.GenericType`, `Formalized.P0057.Component`: the stabilizer of `p` is `X⁰⁰`.
3. `Formalized.P0057.Witness`: a Morley sequence of `p` over `M` gives an external type `p₀`. It is
   the image of `p` under the canonical retraction of P. Simon, *Invariant types in NIP theories*,
   arXiv:1401.6715v2, Section 3.1.
4. `Formalized.P0057.LocallyConstant`: let `A` be externally definable. Every `M`-definable set that
   contains a coset of `X⁰⁰` contains a smaller one in which `g⁻¹A ∈ p₀` holds for all `g ∈ X(M)`
   whose coset is contained in it, or for none of them.
5. `Formalized.P0057.Factor`: so for two external types `q₁`, `q₂` over the same coset there is an
   external type `r` with `r q₁ p₀ = r q₂ p₀`.
6. `Formalized.P0057.Semigroup`: if `q₁` and `q₂` belong to `eF`, multiply by `e` on both sides. In
   the group `eF` one can cancel, and so `q₁ = q₂`.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0057

variable {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}} {U : Type w} [L.Structure U]
  {n : ℕ} {X : Set (Fin n → U)} [Group X] {M : L.ElementarySubstructure U}

/-- Let `p` be a type on `X` all of whose left translates are invariant over `M`, and let its
stabilizer `N` be a normal subgroup. Then the Ellis group is isomorphic to `X/N`. -/
theorem exists_equiv_quotient_stab [Fact (IsDefinableGroup L X (M : Set U))] [Nonempty U] [U ⊨ T]
    (hT : T.IsNIP) (hs : L.SaturatedOver (M : Set U)) {p : Ultrafilter X}
    (hp : IsInvariantType M p) [hN : (stab M p).Normal] {F : Set (ExternalType X M)}
    (hF : IsMinimalFlow F) {e : ExternalType X M} (he : e ∈ F) (hee : IsProduct e e e) :
    ∃ π : ellisGroup F e ≃ X ⧸ stab M p, (∀ q g, Realizes g q.1 → π q = g) ∧
      ∀ q r s, IsProduct q.1 r.1 s.1 → π s = π q * π r := by
  obtain ⟨a, ha⟩ := exists_isMorley p hs
  let := semigroup (X := X) hs
  have hprod {q r s : ExternalType X M} (h : IsProduct q r s) : s = q * r := h.eq_product hs
  have hee' : e * e = e := (hprod hee).symm
  have hFmul (s : ExternalType X M) (q : ExternalType X M) (hq : q ∈ F) : s * q ∈ F :=
    hF.1.product_mem hs s hq
  have hFex (q : ExternalType X M) (hq : q ∈ F) (q' : ExternalType X M) (hq' : q' ∈ F) :
      ∃ s, s * q = q' := hF.exists_product_eq hs hq hq'
  have hmem {q : ExternalType X M} (hq : q ∈ ellisGroup F e) : q ∈ F ∧ e * q = q := by
    obtain ⟨r, hr, h⟩ := hq
    obtain rfl := hprod h
    exact ⟨hFmul e r hr, by rw [← mul_assoc, hee']⟩
  -- the coset of an external type
  choose c hc using fun q : ExternalType X M => exists_realizes hs q
  have hcoset {q : ExternalType X M} {g : X} (hg : Realizes g q) :
      (c q : X ⧸ stab M p) = g := QuotientGroup.eq.2 ((hc q).inv_mul_mem_stab hs hp hg)
  have hcmul (q r : ExternalType X M) :
      (c (q * r) : X ⧸ stab M p) = (c q : X ⧸ stab M p) * (c r : X ⧸ stab M p) :=
    (hc q).mk_product hs hp (hc r) (hc (q * r))
  have hce : (c e : X ⧸ stab M p) = 1 := by
    have h := hcmul e e
    rw [hee'] at h
    exact (mul_eq_left.1 h.symm)
  refine ⟨Equiv.ofBijective (fun q => (c q.1 : X ⧸ stab M p)) ⟨fun q r hqr => ?_, fun x => ?_⟩,
    fun q g hg => hcoset hg, fun q r s h => ?_⟩
  · -- two elements of the Ellis group over the same coset are equal
    obtain ⟨r', hr'⟩ := exists_product_eq hN hT hs hp ha (hc q.1) (hc r.1) (QuotientGroup.eq.1 hqr)
    refine Subtype.ext (eq_of_mul_eq hFmul hFex he hee' (hmem q.2).1 (hmem r.2).1 (hmem q.2).2
      (hmem r.2).2 (r := r') (z := largeType hT hs hp ha) ?_)
    rw [mul_assoc, mul_assoc]
    exact hr'
  · -- every coset occurs
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, hq⟩ := exists_externalType_realizes (M := M) g
    refine ⟨⟨e * (q * e), q * e, hFmul q e he, isProduct_product hs _ _⟩, ?_⟩
    change (c (e * (q * e)) : X ⧸ stab M p) = g
    rw [hcmul, hcmul, hce, one_mul, mul_one, hcoset hq]
  · change (c s.1 : X ⧸ stab M p) = _
    rw [hprod h, hcmul]
    rfl

/-- **The Ellis group conjecture for definably amenable NIP groups** (A. Chernikov and P. Simon,
*Definably amenable NIP groups*, arXiv:1502.04365, Theorem 5.7). Let `T` be an NIP theory, and let
`U` be a `κ`-monster model of `T`, where `κ` is an uncountable strong limit cardinal that is larger
than the language. Let `M` be an elementary substructure of `U` with fewer than `κ` elements, and
let `X` be a group that is definable in `U` with parameters from `M` and definably amenable. Let `F`
be a minimal flow in the space of the external types on `X` over `M`, and let `e` be an idempotent
in `F`. Then `X⁰⁰` is a normal subgroup, and there is a bijection `π` from the Ellis group `eF` onto
the quotient `X/X⁰⁰` with the following properties. If the element `g` of `X` realizes the
restriction of `p ∈ eF` to `M`, then `π(p)` is the coset `gX⁰⁰`, and `π(p * q) = π(p) π(q)`. -/
theorem answer (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hκ : κ.IsStrongLimit) (hκ' : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsMonster κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (hX' : IsDefinablyAmenable L X)
    {F : Set (ExternalType X M)} (hF : IsMinimalFlow F) {e : ExternalType X M} (he : e ∈ F)
    (hee : IsProduct e e e) :
    ∃ _ : (connectedComponent L X κ).Normal, ∃ π : ellisGroup F e ≃ X ⧸ connectedComponent L X κ,
      (∀ p g, Realizes g p.1 → π p = g) ∧
        ∀ p q r, IsProduct p.1 q.1 r.1 → π r = π p * π q := by
  have : Fact (IsDefinableGroup L X (M : Set U)) := ⟨hX⟩
  obtain ⟨p, hp⟩ := exists_isInvariantType (M := M) hT hU hκ'.le hM hX'
  have hN := normal_stab hU hκ' hκ hL hM hp
  rw [connectedComponent_eq_stab hU hκ' hκ hL hM hp]
  exact ⟨hN, exists_equiv_quotient_stab hT ⟨κ, hκ'.le, hM, hU.isSaturated⟩ hp hF he hee⟩

/-- Every external type is realized by an element of `X`, and any two external types `p` and `q`
have exactly one product. If they belong to the Ellis group `eF`, then so does their product. This
is true for all definable groups, in every theory. -/
theorem exists_realizes_and_isProduct (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (p q : ExternalType X M) :
    (∃ g, Realizes g p) ∧ ∃ r, IsProduct p q r ∧ (∀ r', IsProduct p q r' → r' = r) ∧
      ∀ F : Set (ExternalType X M), IsMinimalFlow F → ∀ e, p ∈ ellisGroup F e →
        q ∈ ellisGroup F e → r ∈ ellisGroup F e := by
  have : Fact (IsDefinableGroup L X (M : Set U)) := ⟨hX⟩
  have hs : L.SaturatedOver (M : Set U) := ⟨κ, hκ, hM, hU⟩
  refine ⟨exists_realizes hs p, product hs p q, isProduct_product hs p q,
    fun r' h => h.eq_product hs, fun F hF e hp hq => ?_⟩
  let := semigroup (X := X) hs
  obtain ⟨p', hp', hp⟩ := hp
  obtain ⟨q', hq', hq⟩ := hq
  have hqF : q ∈ F := hq.eq_product hs ▸ hF.1.product_mem hs e hq'
  refine ⟨p' * q, hF.1.product_mem hs p' hqF, ?_⟩
  rw [hp.eq_product hs]
  exact (congrArg (IsProduct e (p' * q)) (mul_assoc e p' q).symm).mp (isProduct_product hs _ _)

/-- There is a minimal flow in the space of the external types on `X` over `M`, and every minimal
flow contains an idempotent. This is true for all definable groups, in every theory. -/
theorem exists_isMinimalFlow_and_isProduct_self (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U)
    (hM : #M < κ) (hX : IsDefinableGroup L X (M : Set U)) :
    (∃ F : Set (ExternalType X M), IsMinimalFlow F) ∧
      ∀ F : Set (ExternalType X M), IsMinimalFlow F → ∃ e ∈ F, IsProduct e e e := by
  have : Fact (IsDefinableGroup L X (M : Set U)) := ⟨hX⟩
  obtain ⟨F, -, hF⟩ := (isSubflow_univ (X := X) (M := M)).exists_isMinimalFlow
  exact ⟨⟨F, hF⟩, fun F hF => hF.exists_isProduct_self ⟨κ, hκ, hM, hU⟩⟩

/-- **`X⁰⁰` is the smallest type-definable subgroup of bounded index.** It is defined as the
intersection of all type-definable subgroups of bounded index. Under the hypotheses of the main
theorem it is itself type-definable and of bounded index. -/
theorem isTypeDefinable_connectedComponent (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    (hκ : κ.IsStrongLimit) (hκ' : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ)
    (hU : L.IsMonster κ U) (hM : #M < κ) (hX : IsDefinableGroup L X (M : Set U))
    (hX' : IsDefinablyAmenable L X) :
    IsTypeDefinable L X κ (connectedComponent L X κ : Set X) ∧
      #(X ⧸ connectedComponent L X κ) < κ := by
  have : Fact (IsDefinableGroup L X (M : Set U)) := ⟨hX⟩
  have hs : L.SaturatedOver (M : Set U) := ⟨κ, hκ'.le, hM, hU.isSaturated⟩
  obtain ⟨p, hp⟩ := exists_isInvariantType (M := M) hT hU hκ'.le hM hX'
  rw [connectedComponent_eq_stab hU hκ' hκ hL hM hp]
  exact ⟨isTypeDefinable_stab hs hp hκ' hL hM, mk_quotient_stab_lt hs hp hκ' hκ hL hM⟩

end P0057
