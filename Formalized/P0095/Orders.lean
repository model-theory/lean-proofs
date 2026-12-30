module

public import Formalized.P0095.Arithmetic

/-!
# P0095: definable partial orders on minimal fields

Let `K` be a minimal field with additional structure (`P0095.DefinesRing`) that is not locally
finite (`P0095.IsLocallyFinite`). That is, some finite subset of `K` generates an infinite subfield.
Every field of characteristic zero has this property (`P0095.not_isLocallyFinite_of_charZero`). We
show the following.

* The quantifier "for all but finitely many" commutes with itself, for all binary relations on `K`
  that are definable with parameters (`P0095.eventually_comm`).
* Every strict partial order on `K` that is definable with parameters is definable with parameters
  from equality alone (`P0095.definable_empty_of_isStrictOrder`). For fields of characteristic zero,
  K. Krupiński, P. Tanović and F. O. Wagner conjectured this in *Around Podewski's conjecture*,
  Fund. Math. 222 (2013), 175–193.

The proof of the first statement is as in `Formalized.P0095.Naturals`: if the quantifier does not
commute with itself, then there is a uniformly definable family of finite subsets of `K` that is
cofinal. By `Formalized.P0095.Arithmetic`, some definable subset of `K` is then infinite and has an
infinite complement, which is impossible in a minimal field.

For the second statement, let `r` be a definable strict partial order. It follows from the first
statement that every element outside of a finite set `G` is comparable with only finitely many
elements. By looking at maximal elements, one sees that only finitely many pairs of comparable
elements lie outside of `G`. For every `e` in `G`, the set of all elements that are larger than `e`
and the set of all elements that are smaller than `e` are finite or cofinite. So `r` is definable
from equality, with finitely many parameters.

Both proofs are those of the paper *Minimal fields are algebraically closed*. The paper has the two
statements for all minimal fields, and `Formalized.P0095.LocallyFinite` proves them in this form. If
`K` is locally finite, then one needs another proof that no uniformly definable family of finite
subsets of `K` is cofinal. The other steps are proved here for all minimal fields
(`P0095.eventually_comm_of_not_hasCofinalFamily`,
`P0095.definable_empty_of_isStrictOrder_of_not_hasCofinalFamily`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w

namespace P0095

/-! ### The quantifier "for all but finitely many" commutes with itself -/

section Commute

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- A minimal field with additional structure that is not locally finite has no uniformly definable
family of finite sets that is cofinal. -/
theorem not_hasCofinalFamily (hK : ¬IsLocallyFinite K) (h : L.IsMinimal K) :
    ¬HasCofinalFamily L K := fun hfam => by
  obtain ⟨D, hD, hinf, hinf'⟩ := exists_definable_infinite_compl_infinite hK hfam
  exact (h.2 D hD).elim hinf hinf'

/-- If a minimal field with additional structure has no uniformly definable cofinal family of finite
sets, then the quantifier "for all but finitely many" commutes with itself for all definable
relations. -/
theorem eventually_comm_of_not_hasCofinalFamily (h : L.IsMinimal K) (hfam : ¬HasCofinalFamily L K)
    {r : K → K → Prop} (hr : L.DefinableMap K fun p : K × K => r p.1 p.2)
    (h₁ : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) :
    ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y := by
  have := h.infinite
  by_contra h₂
  have hev : ∀ᶠ y in cofinite, ¬∀ᶠ x in cofinite, r x y :=
    (h.not_eventually_iff (by fun_prop (disch := assumption))).1 h₂
  -- For all but finitely many `y`, only finitely many `x` satisfy `r x y`. We add the finitely many
  -- `x` for which `r x y` does not hold for all but finitely many `y`.
  let Y (c : Unit → K) : Prop := ¬∀ᶠ x in cofinite, r x (c ())
  let Φ (c : Unit → K) : Set K := {x | (¬∀ᶠ y in cofinite, r x y) ∨ r x (c ())}
  refine hfam ⟨_, isUniformlyDefinable_of_definableMap (Y := Y) (Φ := Φ)
    (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption)), ?_, fun A hA => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact Set.Finite.union h₁ ((h.finite_or_finite (by fun_prop)).resolve_right hc)
  · have hA' : ∀ᶠ y in cofinite, ∀ x ∈ A, (¬∀ᶠ y' in cofinite, r x y') ∨ r x y := by
      rw [eventually_all_finite hA]
      intro x _
      by_cases hx : ∀ᶠ y in cofinite, r x y
      · exact hx.mono fun y hy => Or.inr hy
      · exact Eventually.of_forall fun y => Or.inl hx
    obtain ⟨y, hy, hyA⟩ := (hev.and hA').exists
    exact ⟨_, ⟨fun _ => y, hy, rfl⟩, hyA⟩

end Commute

/-! ### Partial orders -/

section Orders

/-- If a condition holds for only finitely many elements, or fails for only finitely many elements,
then it is definable in every language, with parameters. -/
theorem definableMap_of_finite_or_finite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : M → Prop} (h : {x | p x}.Finite ∨ {x | ¬p x}.Finite) : L.DefinableMap M p := by
  have hfin {q : M → Prop} (hq : {x | q x}.Finite) : L.DefinableMap M q := by
    have := hq.to_subtype
    have key : q = fun x : M => ∃ e : {x | q x}, x = (e : M) :=
      funext fun x => propext ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨e, he⟩ => he ▸ e.2⟩
    rw [key]
    exact .exists_finite fun e => .eq .id (.const _)
  rcases h with h | h
  · exact hfin h
  · simpa using (hfin h).not

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- If a minimal field with additional structure has no uniformly definable cofinal family of finite
sets, then every definable strict partial order on the field is definable from equality alone, with
parameters. -/
theorem definable_empty_of_isStrictOrder_of_not_hasCofinalFamily [Language.empty.Structure K]
    (h : L.IsMinimal K) (hfam : ¬HasCofinalFamily L K) (r : K → K → Prop) [IsStrictOrder K r]
    (hr : L.DefinableMap K fun p : K × K => r p.1 p.2) :
    (univ : Set K).Definable Language.empty {v : Fin 2 → K | r (v 0) (v 1)} := by
  have := h.infinite
  -- For all but finitely many `x`, only finitely many elements are larger than `x`. Otherwise all
  -- but finitely many are larger, for all but finitely many `x`. Since the quantifier commutes with
  -- itself, there are elements `x` and `y` such that each of them is larger than the other one.
  have hsmall {s : K → K → Prop} (hs : L.DefinableMap K fun p : K × K => s p.1 p.2)
      (hasymm : ∀ x y, s x y → ¬s y x) : ∀ᶠ x in cofinite, {y | s x y}.Finite := by
    have h₁ : ¬∀ᶠ x in cofinite, ∀ᶠ y in cofinite, s x y := fun h₁ => by
      obtain ⟨x, hx, hx'⟩ := (h₁.and (eventually_comm_of_not_hasCofinalFamily h hfam hs h₁)).exists
      obtain ⟨y, hy, hy'⟩ := (hx.and hx').exists
      exact hasymm _ _ hy hy'
    refine ((h.not_eventually_iff (by fun_prop (disch := assumption))).1 h₁).mono fun x hx => ?_
    exact (h.finite_or_finite (p := s x) (by fun_prop)).resolve_right hx
  -- The finite set `G` of all elements that are comparable with infinitely many elements.
  let G : Set K := {x | ¬({y | r x y}.Finite ∧ {y | r y x}.Finite)}
  have hG : G.Finite := (hsmall hr fun x y => asymm_of r).and
    (hsmall (s := fun x y => r y x) (by fun_prop) fun x y => asymm_of r)
  have hGd : L.DefinableMap K (· ∈ G) := definableMap_of_finite_or_finite (Or.inl hG)
  -- Only finitely many elements outside of `G` have a larger element outside of `G`.
  let V : Set K := {x | x ∉ G ∧ ∃ y, y ∉ G ∧ r x y}
  have hV : V.Finite := by
    refine (h.finite_or_finite (p := fun x => x ∉ G ∧ ∃ y, y ∉ G ∧ r x y)
      (by fun_prop)).resolve_right fun hV => ?_
    -- Otherwise there is an element `x` of `V` that has no larger element outside of `G` and `V`.
    have hU : (⋃ y ∈ {y | y ∉ V} \ G, {x | r x y}).Finite :=
      (hV.subset sdiff_subset).biUnion fun y hy => (not_not.1 hy.2).2
    obtain ⟨x, hx⟩ := (hV.union hU).exists_notMem
    obtain ⟨hxV, hxU⟩ := not_or.1 hx
    obtain ⟨hxG, y₀, hy₀, hxy₀⟩ : x ∈ V := not_not.1 hxV
    -- Let `y` be a maximal element among the finitely many larger elements outside of `G`.
    have hT : {y | y ∉ G ∧ r x y}.Finite := (not_not.1 hxG).1.subset fun y hy => hy.2
    obtain ⟨⟨y, hyG, hxy⟩, -, hmax⟩ := (hT.wellFoundedOn (r := Function.swap r)).has_min univ
      ⟨⟨y₀, hy₀, hxy₀⟩, trivial⟩
    refine hxU (mem_biUnion (x := y) ⟨fun hyV => ?_, hyG⟩ hxy)
    obtain ⟨-, z, hz, hyz⟩ := hyV
    exact hmax ⟨z, hz, trans_of r hxy hyz⟩ trivial hyz
  have hP : {p : K × K | p.1 ∉ G ∧ p.2 ∉ G ∧ r p.1 p.2}.Finite :=
    (hV.biUnion fun x hx => (not_not.1 hx.1).1.image (Prod.mk x)).subset fun p hp =>
      mem_biUnion (⟨hp.1, p.2, hp.2.1, hp.2.2⟩ : p.1 ∈ V) ⟨p.2, hp.2.2, rfl⟩
  -- The other pairs contain one of the finitely many elements of `G`.
  have := hG.to_subtype
  have := hP.to_subtype
  have key : (fun v : Fin 2 → K => r (v 0) (v 1)) = fun v : Fin 2 → K =>
      (∃ e : G, v 0 = e ∧ r e (v 1)) ∨ (∃ e : G, v 1 = e ∧ r (v 0) e) ∨
        ∃ p : {p : K × K | p.1 ∉ G ∧ p.2 ∉ G ∧ r p.1 p.2}, v 0 = p.1.1 ∧ v 1 = p.1.2 := by
    ext v
    constructor
    · intro hv
      by_cases h₀ : v 0 ∈ G
      · exact Or.inl ⟨⟨_, h₀⟩, rfl, hv⟩
      · by_cases h₁ : v 1 ∈ G
        · exact Or.inr (Or.inl ⟨⟨_, h₁⟩, rfl, hv⟩)
        · exact Or.inr (Or.inr ⟨⟨(v 0, v 1), h₀, h₁, hv⟩, rfl, rfl⟩)
    · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩ | ⟨p, hp, hp'⟩)
      · rwa [he]
      · rwa [he]
      · rw [hp, hp']
        exact p.2.2.2
  have hsec {p : K → Prop} (hp : L.DefinableMap K p) : Language.empty.DefinableMap K p :=
    definableMap_of_finite_or_finite (h.finite_or_finite hp)
  refine definableMap_iff_definable.1 ?_
  rw [key]
  exact .or (.exists_finite fun e => .and (.eq (.apply 0) (.const _))
      ((hsec (p := fun y => r e y) (by fun_prop)).comp (.apply 1)))
    (.or (.exists_finite fun e => .and (.eq (.apply 1) (.const _))
      ((hsec (p := fun x => r x e) (by fun_prop)).comp (.apply 0)))
      (.exists_finite fun p => .and (.eq (.apply 0) (.const _)) (.eq (.apply 1) (.const _))))

end Orders

/-! ### Fields that are not locally finite -/

section Main

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- **The quantifier "for all but finitely many" commutes with itself.** Let `K` be a minimal field
with additional structure that is not locally finite, and let `r` be a binary relation on `K` that
is definable with parameters. Then the following two statements are equivalent: for all but finitely
many `x`, the relation `r x y` holds for all but finitely many `y`; and for all but finitely many
`y`, the relation `r x y` holds for all but finitely many `x`. -/
theorem eventually_comm (hK : ¬IsLocallyFinite K) (h : L.IsMinimal K) {r : K → K → Prop}
    (hr : (univ : Set K).Definable L {v : Fin 2 → K | r (v 0) (v 1)}) :
    (∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) ↔ ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y := by
  have hr' := definableMap_of_definable₂ hr
  exact ⟨eventually_comm_of_not_hasCofinalFamily h (not_hasCofinalFamily hK h) hr',
    eventually_comm_of_not_hasCofinalFamily h (not_hasCofinalFamily hK h)
      (r := fun x y => r y x) (by fun_prop)⟩

/-- **Definable partial orders on minimal fields.** Let `K` be a field that is not locally finite:
some finite subset of `K` generates an infinite subfield. Let `K` have additional structure, that
is, `K` is a structure for a language `L` in which the field operations are definable with
parameters. Suppose that `K` is minimal: every subset of `K` that is definable with parameters is
finite or cofinite. Then every strict partial order `r` on `K` that is definable with parameters is
definable with parameters from equality alone. This means that it is definable in the language
without symbols. On every set there is exactly one structure for this language. -/
theorem definable_empty_of_isStrictOrder [Language.empty.Structure K] (hK : ¬IsLocallyFinite K)
    (h : L.IsMinimal K) (r : K → K → Prop) [IsStrictOrder K r]
    (hr : (univ : Set K).Definable L {v : Fin 2 → K | r (v 0) (v 1)}) :
    (univ : Set K).Definable Language.empty {v : Fin 2 → K | r (v 0) (v 1)} :=
  definable_empty_of_isStrictOrder_of_not_hasCofinalFamily h (not_hasCofinalFamily hK h) r
    (definableMap_of_definable₂ hr)

end Main

end P0095
