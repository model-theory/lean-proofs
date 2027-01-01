module

public import Formalized.Common.KimForking
public import Formalized.Common.Monster
public import Formalized.Common.Rounded.Line
public import Formalized.Common.Rounded.NIP
import Formalized.Common.Rounded.Simple
import Formalized.Common.SimpleNSOP1
import Mathlib.ModelTheory.Skolem

/-!
# P0058: a simple theory without stable Kim-forking over models

A complete theory `T` has *stable Kim-forking over models* if the following holds for every model
`M` of `T`, every set `B ⊇ M` and every complete type `p(x)` over `B` that Kim-forks over `M`: there
are a stable formula `φ(x; y)` with parameters in `M` and a tuple `b` from `B` such that `φ(x; b)`
belongs to `p` and Kim-forks over `M`. The question is:

Does every NSOP₁ theory have stable Kim-forking over models?

The *stable Kim-forking conjecture* says that the answer is yes. See A. Miguel-Gómez, *On stable
Kim-forking and rosy theories*, J. Symb. Log. (2025), arXiv:2503.23936, Conjecture 3.2. S. Mutchnik,
*On the properties SOP_{2^{n+1}+1}*, arXiv:2305.09811 (2023), Remark 2.3, already says that this is
open, and it is part of Question 7.3 in J. Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous
structures and indiscernible sequence invariants*, arXiv:2405.08211 (2024).

The answer is no. The property fails for a theory that is even simple, the theory
`Rounded.line.theory` of rounded distances on the line. Simple theories are NSOP₁
(`FirstOrder.Language.Theory.IsSimple.isNSOP1`), so this answers the question. The property fails
over every model of this theory, and all these models are infinite
(`Rounded.Rounding.infinite_of_model`). The example says nothing about NSOP₁ theories that are not
simple.

## The notions in Lean

* As in the literature, everything takes place in a monster model `𝕄`, that is, in a `κ`-saturated
  and strongly `κ`-homogeneous model of the theory. All sets `B` and all models `M ≼ 𝕄` have fewer
  than `κ` elements. The conventions about the cardinal `κ` differ. Here `κ` is any uncountable
  cardinal, and the property fails in every such model `𝕄`. So the answer does not depend on the
  conventions. Every type over `B` is the type of a tuple `a` in `𝕄`.
* Kim-dividing, Kim-forking and stable Kim-forking over models are defined in
  `Formalized.Common.KimForking`, with the definitions of I. Kaplan and N. Ramsey and of A.
  Miguel-Gómez. The formula `φ(x; b)` Kim-divides over `M` if there are a global type `q` that is
  invariant over `M` and extends the type of `b` over `M`, and a Morley sequence `c₀, c₁, …` of `q`
  over `M`, such that no tuple satisfies all formulas `φ(x; cᵢ)`. It Kim-forks over `M` if it
  implies a disjunction of finitely many formulas that Kim-divide over `M`. A complete type
  Kim-forks over `M` if it contains a formula that does.
* Miguel-Gómez asks in addition that the Morley sequence starts with `b`. This is the same, because
  an automorphism of `𝕄` over `M` takes `c₀` to `b`. The definition asks for *some* type `q` and
  *some* Morley sequence. The answer would not change if it asked for all of them, see
  `P0058.exists_points_forall`.
* A formula with parameters in `M` is written as `φ(x; y, c)`, where `φ(x; y, z)` is a formula
  without parameters and `c` is a tuple from `M`. It is *stable* if there are no tuples `aᵢ` and
  `bⱼ` in `𝕄`, for `i, j ∈ ℕ`, such that `φ(aᵢ; bⱼ, c)` is true if and only if `i < j`.
* `T.IsSimple` means that no formula has the tree property in `T`, and `T.IsNSOP1` means that no
  formula has the property SOP₁ in `T`. Both are defined in `Formalized.Common.Forking`.

These notions are not trivial. By `P0058.exists_points` some types Kim-fork over `M` and others do
not. A monster model in which all formulas are stable has stable Kim-forking over models
(`FirstOrder.Language.hasStableKimForkingIn_of_isStableAt`).

## Main results

* `P0058.not_conjecture`: the conjecture, which is stated as `P0058.Conjecture κ`, is false for
  every uncountable `κ`.
* `P0058.exists_isNSOP1_not_hasStableKimForking`: there is a complete simple theory, and hence an
  NSOP₁ theory, such that no monster model of it has stable Kim-forking over models. Monster models
  exist by `P0058.exists_isMonster`.
* `P0058.not_hasStableKimForkingIn`: the same for the theory of rounded distances on the line. Here
  it is enough that the model is `κ`-saturated.
* `P0058.exists_points`: the reason. For every elementary submodel `M` with fewer than `κ` elements
  there are elements `a`, `a'` and `b` such that the type of `a` over `M ∪ {b}` Kim-forks over `M`,
  and the type of `a'` over `M ∪ {b}` does not, although `a` and `a'` satisfy the same instances
  over `M ∪ {b}` of stable formulas with parameters in `M`.
* `P0058.exists_points_forall`: a stronger form, which shows that for this example the choice of the
  type `q` and of the Morley sequence in the definition of Kim-dividing plays no role.
* `P0058.stableKimForking_fails_over_every_model`: the property fails over every model of the
  theory, because every model is isomorphic to such a submodel `M` of a monster model
  (`P0058.exists_isMonster_equiv`).

## The example and the proof

A model of the theory is divided into components, and the points of a component have positions on
the real line. The positions are not visible. For every `k`, the structure only contains the
differences of the positions, rounded to multiples of `2 * rad k` with an error of at most `rad k`,
where `rad k = 1 / 2 ^ (k + 5)`. If a difference is exactly in the middle between two such
multiples, then both of them are allowed. The language also has unary functions, and for a point and
its image under a function the error may be a little larger. The functions play no role in this
proof. The theory is defined in `Formalized.Common.Rounded.Theory`.

Let `b` be a point that is *isolated* over `M`: no function moves it, and its component contains no
point of `M`. Let `a` be another point in the component of `b` that has the same position as `b` and
is not moved by any function, and let `a'` be isolated over `M ∪ {b}`.

* The type `p` over `𝕄` of a point that is isolated over `𝕄` is invariant over `M`, because all
  isolated points look alike. An invariant type contains no formula that Kim-forks over `M`
  (`FirstOrder.Language.GlobalType.IsInvariant.not_kimForks`). So the type of `a'` over `M ∪ {b}`
  does not Kim-fork over `M`.
* The members of a Morley sequence of `p` lie in different components. So the formula which says
  that `x` is in the component of `b`, and that the difference of the positions is rounded to `0`,
  Kim-divides over `M`. It is true for `a`. Every other global type `q` that is invariant over `M`
  and extends the type of `b` over `M` leads to the same result. The points `c₀`, `b` and `a'` have
  the same type over `M`. So if `q` contained a formula which says that `x` is in the component of
  `c₀`, then by invariance it would contain the same formula for `b` and for `a'`. But `b` and `a'`
  are in different components (`P0058.not_comp_of_isMorleySequence`).
* Now move a new point along the line, from the position of `b` to a position far away, where it
  looks like an isolated point. The truth value of a formula `φ(x; d, c)`, with `d` from `M ∪ {b}`
  and `c` from `M`, can change only at a position where a difference may be rounded in two ways. If
  it changes there, then we take many copies of `b`, and we can choose for each of them how the
  difference is rounded. This shows that `φ(x; y, c)` is not stable
  (`Rounded.Rounding.Frame.realize_iff_of_not_hasPattern`, `P0058.not_hasPattern`). So a stable
  formula has the same truth value for `a` and for `a'`.

## Differences from the paper

**The example is not the one of the paper.** The paper on P0058, *A simple theory without stable
Kim-forking over models*, uses the supersimple theory that J. Freitag and S. Mutchnik constructed in
*A counterexample to the stable forking conjecture*, arXiv:2609.00436 (2026). Here it is replaced by
the theory of rounded distances on the line. Both examples give the same answer, and
`P0058.exists_points` says for the second one what the main theorem of the paper says for the first
one, where `a'` is called `a*`.

The proofs are different as well. The paper quotes the properties of the theory of Freitag and
Mutchnik, the basic theorems on forking in simple theories, and the theorem of Kaplan and Ramsey
that in a simple theory Kim-forking and forking over models are the same. It also extracts an
indiscernible sequence. Here nothing is quoted, and Kim-forking is computed from its definition. The
example of the paper is supersimple. The theory here is simple, but it is not supersimple. This is
`P0042.exists_forall_finite_typeForks` in `Formalized.P0042`, which is not imported here.
-/

@[expose] public noncomputable section

universe w

namespace P0058

open Cardinal FirstOrder Language Rounded Rounding

section Models

variable {𝕄 : Type w} [line.lang.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ line.theory] {F : line.Frame 𝕄}

/-! ### Global types of new points -/

/-- **The type of a new point.** Let the frame `E` extend the frame `F` of the model `𝕄` by one
point. The type of this point over `𝕄` is a global type. It contains a formula if and only if an
equivalent quantifier-free formula is true at the new point. If the new point is isolated, then its
type is invariant over every set. -/
theorem exists_globalType (hF : F.Fits) {E : line.Frame (Option 𝕄)} (hE : F.Embeds E some) :
    ∃ p : line.lang.GlobalType 𝕄 (Fin 1),
      (∀ {β : Type} (φ ψ : line.lang.Formula (Fin 1 ⊕ β)), ψ.IsQF → (φ ⇔[line.theory] ψ) →
        ∀ b : β → 𝕄, p.Contains φ b ↔ E.Realize ψ (Sum.elim (fun _ => none) (some ∘ b))) ∧
      ((∀ n, E.mv n none = none) → (∀ u, ¬E.comp none (some u)) → ∀ A, p.IsInvariant A) := by
  obtain ⟨N, _, _, _, D, i, hD, hi⟩ := E.exists_model_embeds
  let e : 𝕄 ↪ₑ[line.lang] N := (hi.trans hE).toElementaryEmbedding hF hD
  have he : ⇑e = i ∘ some := Frame.Embeds.coe_toElementaryEmbedding _ _ _
  refine ⟨.ofElementaryEmbedding e fun _ => i none, fun φ ψ hψ hφψ b => ?_,
    fun ht hiso A n φ c c' hcc' => ?_⟩
  · have h₁ : φ.Realize (Sum.elim (fun _ => i none) (e ∘ b)) ↔
        ψ.Realize (Sum.elim (fun _ => i none) (e ∘ b)) := hφψ.realize_iff
    rw [GlobalType.contains_ofElementaryEmbedding, h₁, ← hD.frameRealize_iff,
      ← hi.realize_iff hψ, Sum.comp_elim, he]
    rfl
  · rw [GlobalType.contains_ofElementaryEmbedding, GlobalType.contains_ofElementaryEmbedding]
    have ht' (n : ℕ) : D.mv n (i none) = i none := by rw [← hi.mv, ht]
    have hiso' (v : Fin n → 𝕄) (p : List ℕ × Fin n) : ¬D.comp (i none) (D.at (e ∘ v) p) := by
      rw [he, (hi.trans hE).at_comp, Function.comp_apply, hi.comp]
      exact hiso _
    exact hD.sameType_of_isolated hD ht' ht' (hiso' c) (hiso' c') (((e.sameType c).symm.trans
      fun χ => hcc'.realize_formula_iff χ).trans (e.sameType c')) φ

/-! ### Stable formulas -/

/-- A stable formula `φ(x; y, c)` has no pattern in the sense of
`Rounded.Rounding.Frame.HasPattern` for copies of `𝕄` that agree on a set that contains `c`. -/
theorem not_hasPattern {κ : Cardinal.{w}} (h𝕄 : line.lang.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (hF : F.Fits) {n l : ℕ} {φ ψ : line.lang.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))} (hψ : ψ.IsQF)
    (hφψ : φ ⇔[line.theory] ψ) {d : Fin n → 𝕄} {c : Fin l → 𝕄} (hφ : φ.IsStableAt c) {B : Set 𝕄}
    (hc : ∀ i, c i ∈ B) : ¬F.HasPattern B ψ (Sum.elim d c) ℕ := by
  rintro ⟨Z, D, a, b, hb, hB, hD⟩
  have : Nonempty Z := ⟨a ∅⟩
  obtain ⟨N, _, _, _, E, i, hE, hi⟩ := D.exists_model_embeds
  -- the copies of `c` are one tuple, and it has the same type as `c`
  have hc' : line.lang.SameType (i ∘ b 0 ∘ c) c := by
    have := ((hi.trans (hb 0)).toElementaryEmbedding hF hE).sameType c
    rw [Frame.Embeds.coe_toElementaryEmbedding] at this
    exact this.symm
  -- so the points `a {s | r < s}` and the copies of `d` can be moved to `𝕄`
  obtain ⟨f, hf⟩ := h𝕄.exists_sameType_sumElim hκ.le (lift_mk_lt_of_finite hκ.le)
    (lift_mk_lt_of_countable hκ) hc' (Sum.elim (fun r : ℕ => i (a (Set.Ioi r)))
      fun q : ℕ × Fin n => i (b q.1 (d q.2)))
  refine hφ ⟨fun r _ => f (.inl r), fun s k => f (.inr (s, k)), fun r s => ?_⟩
  have key := hf (φ.relabel (Sum.elim (fun _ => .inr (.inl r))
    (Sum.elim (fun k => .inr (.inr (s, k))) .inl)))
  rw [Formula.realize_relabel, Formula.realize_relabel] at key
  have h₁ : Sum.elim (fun _ : Fin 1 => f (.inl r)) (Sum.elim (fun k => f (.inr (s, k))) c) =
      Sum.elim c f ∘ Sum.elim (fun _ => .inr (.inl r))
        (Sum.elim (fun k => .inr (.inr (s, k))) .inl) := by
    funext x
    rcases x with x | x | x <;> rfl
  have h₂ : Sum.elim (i ∘ b 0 ∘ c) (Sum.elim (fun r : ℕ => i (a (Set.Ioi r)))
      fun q : ℕ × Fin n => i (b q.1 (d q.2))) ∘ Sum.elim (fun _ : Fin 1 => .inr (.inl r))
        (Sum.elim (fun k => .inr (.inr (s, k))) .inl) =
      i ∘ Sum.elim (fun _ => a (Set.Ioi r)) (b s ∘ Sum.elim d c) := by
    funext x
    rcases x with x | x | x
    · rfl
    · rfl
    · exact congrArg i (hB _ (hc x) 0 s)
  have h₃ : φ.Realize (i ∘ Sum.elim (fun _ => a (Set.Ioi r)) (b s ∘ Sum.elim d c)) ↔
      ψ.Realize (i ∘ Sum.elim (fun _ => a (Set.Ioi r)) (b s ∘ Sum.elim d c)) := hφψ.realize_iff
  rw [h₁, ← key, h₂, h₃, ← hE.frameRealize_iff, hi.realize_iff hψ, hD]
  exact Set.mem_Ioi

/-! ### The points -/

/-- The formula which says that `x` and `y` are in one component and that their colour of precision
`0` is `g`. For `g = 0` it says that the difference of the two positions is rounded to `0`. -/
abbrev colour (g : ℤ) : line.lang.Formula (Fin 1 ⊕ Fin 1) :=
  (line.colourSymb 0 g).formula₂ (Term.var (.inl 0)) (Term.var (.inr 0))

theorem isQF_colour (g : ℤ) : (colour g).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF

/-- The line is unbounded. -/
theorem exists_lt_norm (r : ℝ) : ∃ p : ℝ, r < ‖p‖ :=
  ⟨|r| + 1, by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith [le_abs_self r]⟩

omit [Nonempty 𝕄] [𝕄 ⊨ line.theory] in
/-- Let `b` and `b'` be points with the same type over `M` in different components, and let `q` be a
global type that is invariant over `M` and extends the type of `b` over `M`. Then the first two
members of every Morley sequence of `q` over `M` are in different components. -/
theorem not_comp_of_isMorleySequence (hF : F.Fits) {M : Set 𝕄} {b b' : Fin 1 → 𝕄}
    (hbb' : line.lang.SameTypeOver M b b') (hcomp : ¬F.comp (b' 0) (b 0))
    {q : line.lang.GlobalType 𝕄 (Fin 1)} (hq : q.IsInvariant M) (hqb : q.Realizes M b)
    {c : ℕ → Fin 1 → 𝕄} (hc : q.IsMorleySequence M c) : ¬F.comp (c 1 0) (c 0 0) := by
  classical
  intro h
  -- the type contains a formula `θ(x; c₀)` which says that `x` is in the component of `c₀`
  let θ := colour (F.col 0 (c 1 0) (c 0 0))
  have h₀ : q.Contains θ (c 0) := ((hc 1).realize_iff θ _ fun k => .inr ⟨0, one_pos, k, rfl⟩).2
    ((hF.realize_colour _ _ _).2 ⟨h, rfl⟩)
  -- by invariance it contains `θ(x; b)` and `θ(x; b')`
  have hcb := ((hc 0).mono Set.subset_union_left).sameTypeOver hqb
  have hb : q.Contains θ b := (hq 1 θ _ _ hcb).1 h₀
  have hb' : q.Contains θ b' := (hq 1 θ _ _ (hcb.trans hbb')).1 h₀
  -- a point that satisfies both formulas connects the two components
  obtain ⟨x, hx⟩ := q.exists_realize {θ.relabel (Sum.map id b), θ.relabel (Sum.map id b')}
    (by simpa [Set.insert_subset_iff] using ⟨hb, hb'⟩)
  have key (d : Fin 1 → 𝕄) (hd : (θ.relabel (Sum.map id d)).Realize (Sum.elim x id)) :
      F.comp (x 0) (d 0) :=
    ((hF.realize_colour _ _ _).1 ((GlobalType.contains_iff_realize x).1 hd)).1
  exact hcomp (F.comp_equiv.trans (F.comp_equiv.symm (key b' (hx _ (by simp))))
    (key b (hx _ (by simp))))

/-- This is `exists_points` below with a stronger first property. The type of `a` over `M ∪ {b}`
contains a formula `φ(x; b)` that Kim-divides over `M` for every choice of the global type and of
the Morley sequence in the definition: if the global type `q` is invariant over `M` and extends the
type of `b` over `M`, and if `c₀, c₁, …` is a Morley sequence of `q` over `M`, then no element
satisfies all formulas `φ(x; cᵢ)`.

So stable Kim-forking also fails if the definition of Kim-dividing asks for *every* such type and
*every* such sequence. The type of `a` still Kim-forks. Since there always are such types and such
sequences, a formula that Kim-forks in the new sense also Kim-forks in the old sense. An instance
of a stable formula as in the third property that belongs to the type of `a` also belongs to the
type of `a'`, which does not Kim-fork in the old sense. So it does not Kim-fork in the new sense. -/
theorem exists_points_forall {κ : Cardinal.{w}} (h𝕄 : line.lang.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (M : line.lang.ElementarySubstructure 𝕄) (hM : #M < κ) :
    ∃ a a' b : Fin 1 → 𝕄,
      (∃ φ : line.lang.Formula (Fin 1 ⊕ Fin 1), φ.Realize (Sum.elim a b) ∧ φ.KimDivides b M ∧
        ∀ q : line.lang.GlobalType 𝕄 (Fin 1), q.IsInvariant M → q.Realizes M b →
          ∀ c : ℕ → Fin 1 → 𝕄, q.IsMorleySequence M c →
            ¬∃ x : Fin 1 → 𝕄, ∀ i, φ.Realize (Sum.elim x (c i))) ∧
      ¬line.lang.TypeKimForks a' (M ∪ Set.range b) M ∧
      ∀ (n l : ℕ) (φ : line.lang.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (d : Fin n → 𝕄)
        (c : Fin l → 𝕄), (∀ i, d i ∈ (M ∪ Set.range b : Set 𝕄)) → (∀ i, c i ∈ M) →
          φ.IsStableAt c → (φ.Realize (Sum.elim a (Sum.elim d c)) ↔
            φ.Realize (Sum.elim a' (Sum.elim d c))) := by
  obtain ⟨F, hF⟩ := line.isRounded_of_model 𝕄
  -- the global type `p₀` of an isolated point, and a Morley sequence of it over `M`
  obtain ⟨E₀, h₀, -⟩ := F.exists_isOnePoint (Q := fun _ => False) (fun _ _ h => h.elim)
    (fun h => h.elim) 0 (fun _ _ => False) (fun _ _ => 0) fun _ _ h => h.elim
  obtain ⟨p₀, hp₀, hinv⟩ := exists_globalType hF h₀.embeds
  have hiso (u : 𝕄) : ¬E₀.comp none (some u) := (h₀.comp_none u).1
  obtain ⟨s, hs⟩ := p₀.exists_isMorleySequence h𝕄 hκ hM
  -- a realization of `p₀` over a set `A` is in the component of no point of `A`
  have far {A : Set 𝕄} {x : Fin 1 → 𝕄} (hx : p₀.Realizes A x) {u : 𝕄} (hu : u ∈ A) :
      ¬F.comp (x 0) u := by
    intro hxu
    have h := (hx.realize_iff (colour (F.col 0 (x 0) u)) (fun _ => u) fun _ => hu).2
      ((hF.realize_colour _ _ _).2 ⟨hxu, rfl⟩)
    rw [hp₀ _ _ (isQF_colour _) (Theory.Iff.refl _)] at h
    let _ := E₀.toStructure
    exact hiso u ((E₀.fits_toStructure.realize_colour _ _ _).1 h).1
  -- the first two members of the sequence are `b` and `a'`
  have hM₀ : p₀.Realizes M (s 0) := (hs 0).mono Set.subset_union_left
  have hM₁ : p₀.Realizes (M ∪ Set.range (s 0)) (s 1) := (hs 1).mono
    (Set.union_subset_union_right _ (by rintro _ ⟨k, rfl⟩; exact ⟨0, one_pos, k, rfl⟩))
  -- the global type `p₁` of a point with the position of `b`, and its realization `a`
  obtain ⟨E₁, h₁, hcol⟩ := F.exists_isOnePoint (Q := F.comp (s 0 0))
    (fun x y hx => ⟨F.comp_equiv.trans (F.comp_equiv.symm hx), F.comp_equiv.trans hx⟩)
    (fun h => h.elim) (F.pos (s 0 0)) (fun _ u => u = s 0 0) (fun _ _ => 0)
    (by rintro k _ rfl -; simp [(rad_pos k).le])
  obtain ⟨p₁, hp₁, -⟩ := exists_globalType hF h₁.embeds
  have hsmall : #(M ∪ Set.range (s 0) : Set 𝕄) < κ := (mk_union_le _ _).trans_lt
    (add_lt_of_lt hκ.le hM ((Set.countable_range (s 0)).le_aleph0.trans_lt hκ))
  obtain ⟨a, ha⟩ := p₁.exists_realizes h𝕄 hκ.le (lift_mk_lt_of_finite hκ.le) hsmall
  refine ⟨a, s 1, s 0, ⟨colour 0, ?_, ?_⟩, ?_, fun n l φ d c hd hc hφ => ?_⟩
  · -- `a` is in the component of `b`, and it has the same position
    refine (ha.realize_iff _ _ fun i => .inr ⟨i, rfl⟩).1
      ((hp₁ _ _ (isQF_colour 0) (Theory.Iff.refl _) _).2 ?_)
    let _ := E₁.toStructure
    exact (E₁.fits_toStructure.realize_colour _ _ _).2
      ⟨(h₁.comp_none _).2 (F.comp_equiv.refl _), hcol 0 _ rfl⟩
  · -- the first two members of a Morley sequence are in different components
    have key (q : line.lang.GlobalType 𝕄 (Fin 1)) (hq : q.IsInvariant M) (hqb : q.Realizes M (s 0))
        (c : ℕ → Fin 1 → 𝕄) (hc : q.IsMorleySequence M c) :
        ¬∃ x : Fin 1 → 𝕄, ∀ i, (colour 0).Realize (Sum.elim x (c i)) := by
      rintro ⟨x, hx⟩
      have hx₀ := ((hF.realize_colour _ _ _).1 (hx 0)).1
      have hx₁ := ((hF.realize_colour _ _ _).1 (hx 1)).1
      exact not_comp_of_isMorleySequence hF (hM₀.sameTypeOver (hM₁.mono Set.subset_union_left))
        (far hM₁ (.inr ⟨0, rfl⟩)) hq hqb hc (F.comp_equiv.trans (F.comp_equiv.symm hx₁) hx₀)
    have hp₀M := hinv h₀.mv_none hiso M
    exact ⟨⟨p₀, hp₀M, hM₀, s, hs, key p₀ hp₀M hM₀ s hs⟩, key⟩
  · -- the type of `a'` is contained in the invariant type `p₀`
    rintro ⟨n, φ, d, hd, hφ, hfork⟩
    exact (hinv h₀.mv_none hiso M).not_kimForks h𝕄 hκ ((hM₁.realize_iff φ d hd).2 hφ) hfork
  · -- a stable formula belongs to `p₁` if and only if it belongs to `p₀`
    obtain ⟨ψ, hψ, hφψ⟩ :=
      (line.hasQuantifierElimination_theory.isQFEquivalent φ).exists_representative
    have hdc (i : Fin n ⊕ Fin l) : Sum.elim d c i ∈ (M ∪ Set.range (s 0) : Set 𝕄) := by
      rcases i with i | i
      exacts [hd i, .inl (hc i)]
    rw [← ha.realize_iff φ _ hdc, ← hM₁.realize_iff φ _ hdc, hp₁ φ ψ hψ hφψ, hp₀ φ ψ hψ hφψ]
    refine Frame.realize_iff_of_not_hasPattern exists_lt_norm h₁.embeds h₁.mv_none h₀.embeds
      h₀.mv_none hiso (B := M) (fun k u hu => ?_) (fun u hu hu' => ?_) hψ
      (not_hasPattern h𝕄 hκ hF hψ hφψ hφ hc)
    · rw [← hF.funMap_move k fun _ => u]
      exact M.toSubstructure.fun_mem _ _ fun _ => hu
    · exact far hM₀ hu ((h₁.comp_none u).1 hu')

/-- **Stable formulas do not see Kim-forking.** Let `𝕄` be a `κ`-saturated model of the theory of
rounded distances on the line, for an uncountable cardinal `κ`. For every elementary submodel `M`
with fewer than `κ` elements there are elements `a`, `a'` and `b` of `𝕄`, written as tuples of
length one, with the following properties.

* The type of `a` over `M ∪ {b}` Kim-forks over `M`.
* The type of `a'` over `M ∪ {b}` does not Kim-fork over `M`.
* If `φ(x; y, c)` is a stable formula with parameters `c` from `M`, and `d` is a tuple from
  `M ∪ {b}`, then `φ(a; d, c)` is true if and only if `φ(a'; d, c)` is true. -/
theorem exists_points {κ : Cardinal.{w}} (h𝕄 : line.lang.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (M : line.lang.ElementarySubstructure 𝕄) (hM : #M < κ) :
    ∃ a a' b : Fin 1 → 𝕄, line.lang.TypeKimForks a (M ∪ Set.range b) M ∧
      ¬line.lang.TypeKimForks a' (M ∪ Set.range b) M ∧
      ∀ (n l : ℕ) (φ : line.lang.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (d : Fin n → 𝕄)
        (c : Fin l → 𝕄), (∀ i, d i ∈ (M ∪ Set.range b : Set 𝕄)) → (∀ i, c i ∈ M) →
          φ.IsStableAt c → (φ.Realize (Sum.elim a (Sum.elim d c)) ↔
            φ.Realize (Sum.elim a' (Sum.elim d c))) := by
  obtain ⟨a, a', b, ⟨φ, hφ, hdiv, -⟩, h⟩ := exists_points_forall h𝕄 hκ M hM
  exact ⟨a, a', b, hdiv.kimForks.typeKimForks (fun i => Or.inr ⟨i, rfl⟩) hφ, h⟩

/-! ### The answer -/

/-- **The counterexample.** Let `κ` be an uncountable cardinal. No `κ`-saturated model of the theory
of rounded distances on the line has stable Kim-forking over models. In particular, no `κ`-monster
model has this property. -/
theorem not_hasStableKimForkingIn {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (h𝕄 : line.lang.IsSaturated κ 𝕄) : ¬line.lang.HasStableKimForkingIn 𝕄 κ := by
  intro h
  -- a countable elementary submodel
  have := line.infinite_of_model 𝕄
  obtain ⟨M, -, hM₀⟩ := exists_elementarySubstructure_card_eq line.lang (∅ : Set 𝕄)
    (ℵ₀ : Cardinal.{w}) le_rfl (by simp) (by simpa using line.card_lang_le) (by simp)
  have hM : #M < κ := (by simpa using hM₀ : #M = ℵ₀) ▸ hκ
  obtain ⟨a, a', b, ha, ha', hst⟩ := exists_points h𝕄 hκ M hM
  have hsmall : #(M ∪ Set.range b : Set 𝕄) < κ := (mk_union_le _ _).trans_lt
    (add_lt_of_lt hκ.le hM ((Set.countable_range b).le_aleph0.trans_lt hκ))
  obtain ⟨n, l, φ, d, c, hd, hc, hφ, had, hfork⟩ := h M _ Set.subset_union_left hsmall 1 a ha
  refine ha' (hfork.typeKimForks (fun i => ?_) ((hst n l φ d c hd hc hφ).1 had))
  rcases i with i | i
  exacts [hd i, .inl (hc i)]

end Models

/-- For every cardinal `κ`, the theory of rounded distances on the line has a model that is
`κ`-saturated and strongly `κ`-homogeneous. -/
theorem exists_isMonster (κ : Cardinal.{w}) :
    ∃ 𝕄 : line.theory.ModelType.{0, 0, w}, line.lang.IsMonster κ 𝕄 :=
  line.isComplete_theory.1.exists_isMonster κ

/-- Every model `N` of the theory of rounded distances on the line is isomorphic to a submodel `M`
as in `exists_points`: an elementary submodel with fewer than `κ` elements of a `κ`-monster model,
for an uncountable cardinal `κ`. -/
theorem exists_isMonster_equiv (N : Type w) [line.lang.Structure N] [Nonempty N]
    [N ⊨ line.theory] :
    ∃ (κ : Cardinal.{w}) (𝕄 : line.theory.ModelType.{0, 0, w})
      (M : line.lang.ElementarySubstructure 𝕄),
      ℵ₀ < κ ∧ line.lang.IsMonster κ 𝕄 ∧ #M < κ ∧ Nonempty (N ≃[line.lang] M) := by
  obtain ⟨𝕄, _, ⟨f⟩, h⟩ := FirstOrder.Language.exists_isMonster.{0, 0, w, 0} (L := line.lang) N
    (Order.succ (max #N ℵ₀))
  have : 𝕄 ⊨ line.theory := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  exact ⟨_, .of line.theory 𝕄, f.elementaryRange, (le_max_right _ _).trans_lt (Order.lt_succ _), h,
    mk_range_le.trans_lt ((le_max_left _ _).trans_lt (Order.lt_succ _)),
    ⟨f.toEmbedding.equivRange⟩⟩

/-- **Stable Kim-forking fails over every model.** Let `N` be a model of the theory of rounded
distances on the line. Then there are an uncountable cardinal `κ`, a `κ`-monster model `𝕄`, an
elementary submodel `M` of `𝕄` with fewer than `κ` elements that is isomorphic to `N`, and elements
`a` and `b` of `𝕄` with the following properties.

* The type of `a` over `M ∪ {b}` Kim-forks over `M`.
* If `φ(x; y, c)` is a stable formula with parameters `c` from `M`, and `d` is a tuple from
  `M ∪ {b}` such that `φ(x; d, c)` belongs to this type, then `φ(x; d, c)` does not Kim-fork
  over `M`. -/
theorem stableKimForking_fails_over_every_model (N : Type w) [line.lang.Structure N] [Nonempty N]
    [N ⊨ line.theory] :
    ∃ (κ : Cardinal.{w}) (𝕄 : line.theory.ModelType.{0, 0, w})
      (M : line.lang.ElementarySubstructure 𝕄),
      ℵ₀ < κ ∧ line.lang.IsMonster κ 𝕄 ∧ #M < κ ∧ Nonempty (N ≃[line.lang] M) ∧
      ∃ a b : Fin 1 → 𝕄, line.lang.TypeKimForks a (M ∪ Set.range b) M ∧
        ∀ (n l : ℕ) (φ : line.lang.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (d : Fin n → 𝕄)
          (c : Fin l → 𝕄), (∀ i, d i ∈ (M ∪ Set.range b : Set 𝕄)) → (∀ i, c i ∈ M) →
            φ.IsStableAt c → φ.Realize (Sum.elim a (Sum.elim d c)) →
              ¬φ.KimForks (Sum.elim d c) (M : Set 𝕄) := by
  obtain ⟨κ, 𝕄, M, hκ, h𝕄, hM, hN⟩ := exists_isMonster_equiv N
  obtain ⟨a, a', b, ha, ha', hst⟩ := exists_points h𝕄.isSaturated hκ M hM
  refine ⟨κ, 𝕄, M, hκ, h𝕄, hM, hN, a, b, ha, fun n l φ d c hd hc hφ had hfork => ?_⟩
  refine ha' (hfork.typeKimForks (fun i => ?_) ((hst n l φ d c hd hc hφ).1 had))
  rcases i with i | i
  exacts [hd i, .inl (hc i)]

/-- **A simple theory without stable Kim-forking.** There is a complete theory that is simple, and
hence NSOP₁, such that no monster model of it, in any universe and for any uncountable cardinal `κ`,
has stable Kim-forking over models. -/
theorem exists_isNSOP1_not_hasStableKimForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete ∧ T.IsSimple ∧ T.IsNSOP1 ∧
      ∀ (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T],
        ℵ₀ < κ → L.IsMonster κ 𝕄 → ¬L.HasStableKimForkingIn 𝕄 κ :=
  ⟨line.lang, line.theory, line.isComplete_theory, line.isSimple_theory,
    line.isSimple_theory.isNSOP1, fun _ _ _ _ _ hκ h => not_hasStableKimForkingIn hκ h.isSaturated⟩

/-- **The stable Kim-forking conjecture**, for monster models that are `κ`-saturated and strongly
`κ`-homogeneous. Let `T` be a complete NSOP₁ theory in a language with fewer than `κ` symbols. Then
every such monster model of `T` has stable Kim-forking over models.

The language and the monster model are in the lowest universe. This makes the negation of the
statement stronger. -/
def Conjecture (κ : Cardinal.{0}) : Prop :=
  ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNSOP1 →
    ∀ (𝕄 : Type) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
      L.HasStableKimForkingIn 𝕄 κ

/-- **The answer to the question.** The stable Kim-forking conjecture is false for every uncountable
cardinal `κ`. -/
theorem not_conjecture {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) : ¬Conjecture κ := by
  intro h
  obtain ⟨𝕄, h𝕄⟩ := exists_isMonster κ
  exact not_hasStableKimForkingIn hκ h𝕄.isSaturated (h line.lang line.theory
    (line.card_lang_le.trans_lt hκ) line.isComplete_theory line.isSimple_theory.isNSOP1 𝕄 h𝕄)

end P0058
