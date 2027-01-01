module

public import Formalized.Common.InvariantTypes
public import Formalized.Common.ThornForking
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Formalized.Common.DefinableGroupFamily
import Formalized.Common.Hyperimaginary.Orbits
import Formalized.Common.Monster.Size
import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.ThornIndependence
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Thorn-forking in stable theories, and two examples

Every type that thorn-forks also forks (`FirstOrder.Language.TypeThornForks.typeForks`). In stable
theories the converse is true, too. This is due to A. Onshuus, *Properties and consequences of
thorn-independence*, J. Symb. Log. 71 (2006), 1–21; it is Corollary 5.1.3 in version 2 of the
preprint arXiv:math/0205004. We give a different proof, by global types and canonical parameters.

## Main results

* `FirstOrder.Language.Theory.IsStable.typeThornForks_iff_typeForks`: in a stable theory a type
  thorn-forks if and only if it forks.
* `FirstOrder.Language.typeThornForks_of_divides`: in every theory, a type thorn-forks over `C` if
  it contains a formula `ψ(x; d)` that divides over `C`, where the formula `ψ(x; y)` is stable.
* `FirstOrder.Language.exists_globalType_not_thornForks`: a type that does not thorn-fork over `C`
  extends to a global type none of whose formulas thorn-forks over `C`.
* `FirstOrder.Language.GlobalType.definable_setOf_contains`: definability of types. Global types
  over `ℵ₀`-saturated models are definable with respect to stable formulas.
* `Set.Definable.exists_canonicalParameter`: every definable set has a canonical parameter, which is
  an imaginary.
* `FirstOrder.Language.typeThornForks_of_class`: if an imaginary `d` is the class of a part of the
  tuple `a`, is fixed by the automorphisms over `B` and is not algebraic over `C`, then the type of
  `a` over `B` thorn-forks over `C`.

## The proof

Let `p` be a global type none of whose formulas thorn-forks over `C`, and let `ψ(x; y)` be a stable
formula such that `ψ(x; d)` belongs to `p`. The main step is that `ψ(x; d)` does not divide over `C`
(`FirstOrder.Language.GlobalType.not_divides_of_contains`). Suppose that it does.

* The set `D` of all `c` such that `ψ(x; c)` belongs to `p` is definable. Let `δ` be its canonical
  parameter. It is not algebraic over `C`: otherwise infinitely many conjugates of `d` over `C` lie
  in one conjugate of `D`, and this contradicts that `ψ(x; d)` divides over `C`.
* There are `a₁, …, aₙ` such that `aᵢ` realizes `p` over `C`, a representative of `δ` and
  `a₁, …, aᵢ₋₁`, and such that `D` is determined by `a₁, …, aₙ`. So `δ` is algebraic over `C` and
  `a₁, …, aₙ`. Let `i` be minimal such that `δ` is algebraic over `C` and `a₁, …, aᵢ`. Then `aᵢ`
  satisfies a formula with parameters `δ`, `a₁, …, aᵢ₋₁` and from `C` that thorn-divides over `C`
  (`FirstOrder.Language.exists_thornDivides`). This formula belongs to `p`, a contradiction.

## The examples

* `FirstOrder.Language.typeThornForks_empty_iff`: in a pure set the type of `a` over `B` thorn-forks
  over `C` if and only if some member of `a` lies in `B` and not in `C`.
* An equivalence relation with infinitely many infinite classes. Let `a` and `b` be different
  elements of one class. The type of `a` over `b` thorn-forks over the empty set
  (`FirstOrder.Language.typeThornForks_class`). This is seen by the formula "`x` lies in `d`", where
  the imaginary `d` is the class of `b`. But no finite number of formulas `ψ(x, d)` whose parameters
  `d` are tuples of elements can show it
  (`FirstOrder.Language.exists_forall_not_holds_of_rel_eq_bot`). So one has to work in `T^eq`. This
  is a special case of Example 4.5 in the preprint of 13 February 2007 of H. Adler, *A geometric
  introduction to forking and thorn-forking*, J. Math. Log. 9 (2009), 1–20.
-/

@[expose] public section

universe u v w l u₁ u₂

open Cardinal

namespace FirstOrder.Language

/-! ### Definability of types -/

section Definability

variable {L : Language.{u, v}} {T : L.Theory} {α : Type u₁} {β : Type u₂} {χ : L.Formula (α ⊕ β)}

/-- If the negation of a formula has the order property, then the formula has it, too: turn finite
parts of the sequences around. -/
private theorem hasOrderProperty_of_not (h : T.HasOrderProperty χ.not) : T.HasOrderProperty χ := by
  obtain ⟨M, _, _, _, a, b, hab⟩ := h
  refine Theory.hasOrderProperty_iff_forall_nat.2 fun k => ⟨M, inferInstance, inferInstance,
    inferInstance, fun i => a (k - 1 - i), fun j => b (k - j), fun i j => ?_⟩
  have h₁ := hab (k - 1 - i) (k - j)
  rw [Formula.realize_not] at h₁
  rw [← not_iff_not, h₁]
  omega

variable {U : Type w} [L.Structure U] {κ : Cardinal.{w}}

/-- A criterion for the order property. Suppose that `χ(xᵢ; cⱼ)` is true and `χ(xᵢ; c'ⱼ)` is false
for `j ≤ i`, and that they have the same truth value for `i < j`. By Ramsey's theorem we may assume
that this value is always the same. So `χ` or its negation has the order property. -/
private theorem hasOrderProperty_of_forall [Nonempty U] [U ⊨ T] {x : ℕ → α → U} {c c' : ℕ → β → U}
    (h : ∀ i j, i < j → (χ.Realize (Sum.elim (x i) (c j)) ↔ χ.Realize (Sum.elim (x i) (c' j))))
    (h' : ∀ i j, j ≤ i → χ.Realize (Sum.elim (x i) (c j)) ∧ ¬χ.Realize (Sum.elim (x i) (c' j))) :
    T.HasOrderProperty χ := by
  obtain ⟨a, g, hg, hga⟩ := Set.exists_strictMono_tuple_color
    fun v : Fin 2 → ℕ => χ.Realize (Sum.elim (x (v 0)) (c (v 1)))
  have key {i j : ℕ} (hij : i < j) : χ.Realize (Sum.elim (x (g i)) (c (g j))) ↔ a :=
    iff_of_eq (hga ![i, j] (by simpa [Fin.strictMono_iff_lt_succ] using hij))
  by_cases ha : a
  · refine .of_model (M := U) ⟨fun i => x (g i), fun j => c' (g j), fun i j => ⟨fun hij => ?_,
      fun hij => (h _ _ (hg hij)).1 ((key hij).2 ha)⟩⟩
    exact not_le.1 fun hji => (h' _ _ (hg.monotone hji)).2 hij
  · refine hasOrderProperty_of_not (.of_model (M := U) ⟨fun i => x (g i), fun j => c (g j),
      fun i j => ⟨fun hij => ?_, fun hij => Formula.realize_not.2 fun h₁ => ha ((key hij).1 h₁)⟩⟩)
    exact not_le.1 fun hji => Formula.realize_not.1 hij (h' _ _ (hg.monotone hji)).1

namespace GlobalType

/-- The elements that occur in a list of tuples. -/
private def members (s : List (α → U)) : Set U := {z | ∃ x ∈ s, z ∈ Set.range x}

private theorem members_nil : members ([] : List (α → U)) = ∅ := by
  ext
  simp [members]

private theorem members_cons (x : α → U) (s : List (α → U)) :
    members (x :: s) = Set.range x ∪ members s := by
  ext
  simp [members]

private theorem finite_members [Finite α] (s : List (α → U)) : (members s).Finite := by
  induction s with
  | nil => exact members_nil (α := α) (U := U) ▸ Set.finite_empty
  | cons x s ih => exact members_cons x s ▸ (Set.finite_range x).union ih

/-- A **chain** of realizations of the global type `p` over the set `W₀`: every tuple of the list
realizes `p` over `W₀` and the elements of the tuples behind it. -/
private def IsChain (p : L.GlobalType U α) (W₀ : Set U) : List (α → U) → Prop
  | [] => True
  | x :: s => p.Realizes (W₀ ∪ members s) x ∧ IsChain p W₀ s

/-- Let `χ(x; y)` be a stable formula. Then finitely many realizations of a global type `p`
determine which formulas `χ(x; c)` belong to `p`. They can be chosen as a chain over a given small
set. -/
private theorem exists_isChain [Finite α] [Finite β] (hχ : T.IsStableFormula χ) [Nonempty U]
    [U ⊨ T] (hU : L.IsSaturated κ U) (hκ : ℵ₀ ≤ κ) (p : L.GlobalType U α) {W₀ : Set U}
    (hW₀ : #W₀ < κ) : ∃ s, p.IsChain W₀ s ∧ ∀ c c' : β → U,
      (∀ x ∈ s, χ.Realize (Sum.elim x c) ↔ χ.Realize (Sum.elim x c')) →
        (p.Contains χ c ↔ p.Contains χ c') := by
  by_contra! hno
  -- Otherwise we can go on for ever: given a chain `s`, choose `c` and `c'` that `s` does not
  -- distinguish, but `p` does, and then `x` that realizes `p` over the set `W` of all elements that
  -- have been used, `c` and `c'`.
  let State := {S : List (α → U) × Set U // p.IsChain W₀ S.1 ∧ W₀ ∪ members S.1 ⊆ S.2 ∧ #S.2 < κ}
  have step (S : State) : ∃ (c c' : β → U) (x : α → U) (S' : State),
      ((∀ u ∈ S.1.1, χ.Realize (Sum.elim u c) ↔ χ.Realize (Sum.elim u c')) ∧
        p.Contains χ c ∧ ¬p.Contains χ c') ∧ p.Realizes (S.1.2 ∪ (Set.range c ∪ Set.range c')) x ∧
          S'.1.1 = x :: S.1.1 ∧ S.1.2 ∪ (Set.range c ∪ Set.range c') ⊆ S'.1.2 := by
    obtain ⟨⟨s, W⟩, hs, hW, hWκ⟩ := S
    obtain ⟨c, c', hcc', hD⟩ : ∃ c c' : β → U,
        (∀ u ∈ s, χ.Realize (Sum.elim u c) ↔ χ.Realize (Sum.elim u c')) ∧
          p.Contains χ c ∧ ¬p.Contains χ c' := by
      obtain ⟨c, c', hcc', hD | hD⟩ := hno s hs
      exacts [⟨c, c', hcc', hD⟩, ⟨c', c, fun u hu => (hcc' u hu).symm, hD.2, hD.1⟩]
    have hlt {W F : Set U} (hW : #W < κ) (hF : F.Finite) : #↥(W ∪ F) < κ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hκ hW (hF.mk_lt_aleph0.trans_le hκ))
    have hW' := hlt hWκ ((Set.finite_range c).union (Set.finite_range c'))
    obtain ⟨x, hx⟩ := p.exists_realizes hU hκ (lift_mk_lt_of_finite hκ) hW'
    refine ⟨c, c', x, ⟨(x :: s, W ∪ (Set.range c ∪ Set.range c') ∪ Set.range x),
      ⟨hx.mono (hW.trans Set.subset_union_left), hs⟩, ?_, hlt hW' (Set.finite_range x)⟩,
        ⟨hcc', hD⟩, hx, rfl, Set.subset_union_left⟩
    rw [members_cons, Set.union_left_comm, Set.union_comm]
    exact Set.union_subset_union_left _ (hW.trans Set.subset_union_left)
  choose c c' x next hc hx hnext hW using step
  let S (i : ℕ) : State :=
    i.rec ⟨([], W₀), trivial, by rw [members_nil, Set.union_empty], hW₀⟩ fun _ S => next S
  have hS : Monotone fun i => (S i).1.2 :=
    monotone_nat_of_le_succ fun i => Set.subset_union_left.trans (hW (S i))
  have hmem {i j : ℕ} (hij : i < j) : x (S i) ∈ (S j).1.1 := by
    induction j, hij using Nat.le_induction with
    | base => exact hnext (S i) ▸ List.mem_cons_self
    | succ j _ ih => exact hnext (S j) ▸ List.mem_cons_of_mem _ ih
  -- so `χ` has the order property
  refine hχ (hasOrderProperty_of_forall (x := fun i => x (S i)) (c := fun i => c (S i))
    (c' := fun i => c' (S i)) (fun i j hij => (hc (S j)).1 _ (hmem hij)) fun i j hji => ?_)
  have hj : Set.range (c (S j)) ∪ Set.range (c' (S j)) ⊆
      (S i).1.2 ∪ (Set.range (c (S i)) ∪ Set.range (c' (S i))) := by
    rcases hji.lt_or_eq with hji | rfl
    · exact ((Set.subset_union_right.trans (hW (S j))).trans (hS hji)).trans Set.subset_union_left
    · exact Set.subset_union_right
  exact ⟨((hx (S i)).realize_iff χ _ fun l => hj (.inl ⟨l, rfl⟩)).1 (hc (S j)).2.1,
    mt ((hx (S i)).realize_iff χ _ fun l => hj (.inr ⟨l, rfl⟩)).2 (hc (S j)).2.2⟩

/-- **Definability of types.** Let `U` be an `ℵ₀`-saturated model of a theory, `χ(x; y)` a stable
formula and `p` a global type over `U`. Then the set of all tuples `c` such that `χ(x; c)` belongs
to `p` is definable with parameters from `U`. -/
theorem definable_setOf_contains [Finite α] [Finite β] (hχ : T.IsStableFormula χ) [Nonempty U]
    [U ⊨ T] (hU : L.IsSaturated (ℵ₀ : Cardinal.{w}) U) (p : L.GlobalType U α) :
    (Set.univ : Set U).Definable L {c | p.Contains χ c} := by
  classical
  obtain ⟨s, -, hs⟩ := p.exists_isChain hχ hU le_rfl (W₀ := ∅) (by simpa using aleph0_pos)
  have : Finite {x // x ∈ s} := s.finite_toSet.to_subtype
  -- the set is a Boolean combination of the sets `{c | χ(x; c)}` with `x ∈ s`
  let sig (c : β → U) : Set {x // x ∈ s} := {x | χ.Realize (Sum.elim x.1 c)}
  have : {c | p.Contains χ c} = ⋃ S : {S // ∃ c, p.Contains χ c ∧ sig c = S}, ⋂ x : {x // x ∈ s},
      if x ∈ S.1 then {c | χ.Realize (Sum.elim x.1 c)} else {c | χ.Realize (Sum.elim x.1 c)}ᶜ := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨fun hc => ⟨⟨_, c, hc, rfl⟩, fun x => ?_⟩, ?_⟩
    · split_ifs with hx
      exacts [hx, hx]
    · rintro ⟨⟨_, c', hc', rfl⟩, hc⟩
      refine (hs c' c fun x hx => ?_).1 hc'
      have := hc ⟨x, hx⟩
      split_ifs at this with hx'
      exacts [iff_of_true hx' this, iff_of_false hx' this]
  rw [this]
  refine Set.definable_iUnion_of_finite fun S => Set.definable_iInter_of_finite fun x => ?_
  have hx : (Set.univ : Set U).Definable L {c : β → U | χ.Realize (Sum.elim x.1 c)} := by
    convert (χ.relabel Sum.swap).definable_realize_sumElim x.1 using 2
    ext c
    rw [Formula.realize_relabel, Sum.elim_swap]
  split_ifs
  exacts [hx, hx.compl]

end GlobalType

end Definability

/-! ### Canonical parameters -/

/-- **Canonical parameters.** For each definable set `D` of finite tuples there is an imaginary `δ`
such that an automorphism fixes `δ` if and only if it maps `D` onto itself. -/
theorem _root_.Set.Definable.exists_canonicalParameter {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {β : Type*} [Finite β] {D : Set (β → M)}
    (hD : (Set.univ : Set M).Definable L D) : ∃ δ : Hyperimaginary.{u, v, w, l} L M,
      δ.IsImaginary ∧ ∀ σ : M ≃[L] M, δ.map σ = δ ↔ ∀ c, σ ∘ c ∈ D ↔ c ∈ D := by
  obtain ⟨k, e, ζ, -, hζ⟩ := hD.exists_formula_fin
  -- two parameters are equivalent if they define the same set
  have hdef : (∅ : Set M).Definable L {x : ULift.{l} (Fin k) ⊕ ULift.{l} (Fin k) → M |
      ∀ c : β → M, ζ.Realize (Sum.elim c ((x ∘ Sum.inl) ∘ ULift.up)) ↔
        ζ.Realize (Sum.elim c ((x ∘ Sum.inr) ∘ ULift.up))} := by
    refine Set.empty_definable_iff.2 ⟨Formula.iAlls β
      ((ζ.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inl ⟨j⟩))).iff
        (ζ.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr ⟨j⟩))) :
          L.Formula ((ULift.{l} (Fin k) ⊕ ULift.{l} (Fin k)) ⊕ β)), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_iAlls, Formula.realize_iff,
      Formula.realize_relabel, Sum.comp_elim]
    rfl
  let S : HyperSort.{u, v, w, l} L M :=
    { Index := ULift.{l} (Fin k)
      rel :=
        { r := fun x y => ∀ c : β → M, ζ.Realize (Sum.elim c (x ∘ ULift.up)) ↔
            ζ.Realize (Sum.elim c (y ∘ ULift.up))
          iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h h' c => (h c).trans (h' c)⟩ }
      typeDefinable := hdef.typeDefinable }
  refine ⟨.of S (e ∘ ULift.down), ⟨inferInstanceAs (Finite (ULift (Fin k))), hdef⟩, fun σ => ?_⟩
  have key (c : β → M) : ζ.Realize (Sum.elim (σ ∘ c) (σ ∘ e)) ↔ c ∈ D := by
    rw [← Sum.comp_elim, ← hζ]
    exact (σ.sameType _ ζ).symm
  rw [Hyperimaginary.map_of, Hyperimaginary.of_eq_of]
  constructor
  · exact fun h c => (hζ _).symm.trans ((h (σ ∘ c)).symm.trans (key c))
  · intro h c
    have hc : σ ∘ σ.symm ∘ c = c := funext fun i => σ.apply_symm_apply _
    have h₁ := (key (σ.symm ∘ c)).trans (h (σ.symm ∘ c)).symm
    rw [hc] at h₁
    exact h₁.trans (hζ c).symm

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄] {α : Type u₁} {m n : ℕ}

/-! ### Extension to a global type -/

/-- **Extension to a global type.** If the type of `a` over `B` does not thorn-fork over `C`, then
it is the restriction of a global type none of whose formulas thorn-forks over `C`. See Adler,
Remark 4.6. -/
theorem exists_globalType_not_thornForks {a : α → 𝕄} {B C : Set 𝕄}
    (ha : ¬L.TypeThornForks a B C) : ∃ p : L.GlobalType 𝕄 α, p.Realizes B a ∧
      ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄), p.Contains φ b →
        ¬φ.ThornForks b C := by
  -- the filter that is generated by the type and the negations of formulas that thorn-divide
  let F : Filter (α → 𝕄) :=
    { sets := {X | ∃ Ψ : Set (ImaginaryFormula.{u, v, l, u₁} L 𝕄 α), Ψ.Finite ∧
        (∀ ψ ∈ Ψ, ψ.ThornDivides (Hyperimaginary.ofElem '' C)) ∧ ∀ σ : 𝕄 ≃[L] 𝕄,
          FixesAll σ (Hyperimaginary.ofElem '' B) → σ ∘ a ∈ X ∨ ∃ ψ ∈ Ψ, ψ.Holds (σ ∘ a)}
      univ_sets := ⟨∅, Set.finite_empty, by simp, fun _ _ => .inl trivial⟩
      sets_of_superset := fun ⟨Ψ, hΨ, hdiv, hcov⟩ hXY =>
        ⟨Ψ, hΨ, hdiv, fun σ hσ => (hcov σ hσ).imp_left fun h => hXY h⟩
      inter_sets := by
        rintro X Y ⟨Ψ, hΨ, hdiv, hcov⟩ ⟨Ψ', hΨ', hdiv', hcov'⟩
        refine ⟨Ψ ∪ Ψ', hΨ.union hΨ', fun ψ hψ => hψ.elim (hdiv ψ) (hdiv' ψ), fun σ hσ => ?_⟩
        rcases hcov σ hσ with h | ⟨ψ, hψ, h⟩
        · exact (hcov' σ hσ).imp (fun h' => ⟨h, h'⟩) fun ⟨ψ, hψ, h'⟩ => ⟨ψ, .inr hψ, h'⟩
        · exact .inr ⟨ψ, .inl hψ, h⟩ }
  have : F.NeBot := by
    refine ⟨fun hF => ha ?_⟩
    obtain ⟨Ψ, hΨ, hdiv, hcov⟩ := Filter.empty_mem_iff_bot.2 hF
    exact ⟨Ψ, hΨ, hdiv, fun σ hσ => (hcov σ hσ).resolve_left id⟩
  refine ⟨.limit (.of F) id, fun φ hφ => ?_, fun n φ b hφ ⟨Ψ, hΨ, hdiv, hcov⟩ => ?_⟩
  · have hF : {x | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ b ∈ B, σ b = b) ∧ σ ∘ a = x} ∈ F :=
      ⟨∅, Set.finite_empty, by simp, fun σ hσ => .inl ⟨σ, fixesAll_image_ofElem_iff.1 hσ, rfl⟩⟩
    obtain ⟨_, hx, σ, hσ, rfl⟩ :=
      ((GlobalType.contains_limit.1 hφ).and (Ultrafilter.of_le F hF)).exists
    have hB : σ ∘ (fun b : B => (b : 𝕄)) = fun b : B => (b : 𝕄) := funext fun b => hσ b b.2
    rw [id, ← hB, ← Sum.comp_elim] at hx
    exact (σ.sameType _ φ).2 hx
  · have hF : {x | ∀ ψ ∈ Ψ, ¬ψ.Holds x} ∈ F := ⟨Ψ, hΨ, hdiv, fun σ _ =>
      or_iff_not_imp_right.2 fun h ψ hψ hψa => h ⟨ψ, hψ, hψa⟩⟩
    obtain ⟨x, hx, hx'⟩ := ((GlobalType.contains_limit.1 hφ).and (Ultrafilter.of_le F hF)).exists
    obtain ⟨ψ, hψ, hψx⟩ := hcov x hx
    exact hx' ψ hψ hψx

/-! ### Forking and thorn-forking in stable theories -/

/-- Let `p` be a global type none of whose formulas thorn-forks over `C`, and let `s` be a chain of
realizations of `p` over a set `W₀ ⊇ C`. If an imaginary with a representative in `W₀` is algebraic
over `C` and the elements of `s`, then it is algebraic over `C`. -/
private theorem mem_aclEq_of_isChain (h : L.IsMonster univ.{l, l + 1} 𝕄)
    {p : L.GlobalType 𝕄 (Fin m)} {C W₀ : Set 𝕄} [Small.{l} C] [Small.{l} W₀] (hC : C ⊆ W₀)
    (hp : ∀ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄), p.Contains φ b →
      ¬φ.ThornForks b C) {δ : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (hδW : δ.HasRepIn W₀)
    {s : List (Fin m → 𝕄)} (hs : p.IsChain W₀ s)
    (hδ : δ ∈ aclEq (Hyperimaginary.ofElem '' (C ∪ GlobalType.members s))) :
    δ ∈ aclEq (Hyperimaginary.ofElem '' C) := by
  induction s with
  | nil => rwa [GlobalType.members_nil, Set.union_empty] at hδ
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := hs
    refine ih hs (by_contra fun hδ' => ?_)
    have := (GlobalType.finite_members s).to_subtype
    rw [GlobalType.members_cons, Set.union_left_comm, Set.image_union] at hδ
    -- otherwise `x` satisfies a formula `ψ(x, d)` that thorn-divides over `C`
    obtain ⟨I, d, ψ, hd, hψd, hψx, hψ⟩ := exists_thornDivides h
      (by rintro _ ⟨z, -, rfl⟩; exact Hyperimaginary.isImaginary_ofElem z) hδ hδ'
    -- it is given by a formula with parameters from `W₀` and `s`, so it belongs to `p`
    have hW : ψ.param.HasRepIn (W₀ ∪ GlobalType.members s) := hψd ▸ .prod fun i => by
      rcases hd i with hi | ⟨z, hz, hi⟩
      · exact hi ▸ hδW.mono Set.subset_union_left
      · exact hi ▸ Hyperimaginary.hasRepIn_ofElem (Set.union_subset_union_left _ hC hz)
    obtain ⟨k, b, φ, hb, hφ⟩ := (ψ.definable_setOf_holds h hW).exists_formula_fin
    refine hp k φ b ((hx.realize_iff φ b hb).2 ((hφ x).2 hψx))
      ⟨{ψ}, Set.finite_singleton ψ, ?_, fun y hy => ⟨ψ, rfl, (hφ y).1 hy⟩⟩
    rintro _ rfl
    exact hψ _ (Set.image_mono Set.subset_union_left)

/-- **Stable formulas that divide.** Let `p` be a global type none of whose formulas thorn-forks
over the small set `C`. If the formula `ψ(x; y)` is stable and `ψ(x; d)` belongs to `p`, then
`ψ(x; d)` does not divide over `C`. -/
theorem GlobalType.not_divides_of_contains {T : L.Theory} [Nonempty 𝕄] [𝕄 ⊨ T]
    (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] {p : L.GlobalType 𝕄 (Fin m)}
    {C : Set 𝕄} [Small.{l} C] (hp : ∀ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄),
      p.Contains φ b → ¬φ.ThornForks b C) {ψ : L.Formula (Fin m ⊕ Fin n)}
    (hψ : T.IsStableFormula ψ) {d : Fin n → 𝕄} (hd : p.Contains ψ d) : ¬ψ.Divides d C := by
  intro hdiv
  obtain ⟨κ, -, _, _, _⟩ := h.exists_bigMonster aleph0_lt_univ (lift_mk_lt_lift_univ L.Symbols)
    (A := C) (mk_lt_univ _)
  obtain ⟨k, c, hc, hk⟩ := Formula.divides_iff_exists_conjOver.1 hdiv
  -- the canonical parameter `δ` of the set of all `c` such that `ψ(x; c)` belongs to `p`
  obtain ⟨δ, hδ, hδσ⟩ := (p.definable_setOf_contains hψ
    (h.mono aleph0_lt_univ.le).isSaturated).exists_canonicalParameter.{u, v, l + 1, l}
  -- it is not algebraic over `C`, because `ψ(x; d)` divides over `C`
  have hinf : δ ∉ aclEq (Hyperimaginary.ofElem '' C) := by
    rintro ⟨-, hfin⟩
    choose σ hσ hσc using hc
    have := hfin.to_subtype
    let f (i : ℕ) : δ.conjugates (Hyperimaginary.ofElem '' C) :=
      ⟨δ.map (σ i), σ i, fixesAll_image_ofElem_iff.2 (hσ i), rfl⟩
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
    have hy' : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
    obtain ⟨s, hsy, hs⟩ := hy'.exists_subset_card_eq k
    obtain ⟨i₀, hi₀⟩ := hy'.nonempty
    have hmem (i : ℕ) (hi : i ∈ s) : p.Contains ψ ((σ i₀).symm ∘ c i) := by
      have h₁ : δ.map ((σ i₀).symm.comp (σ i)) = δ := by
        rw [← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff]
        exact congrArg Subtype.val ((hsy hi).trans hi₀.symm)
      rw [← hσc i]
      exact ((hδσ _).1 h₁ d).2 hd
    obtain ⟨x, hx⟩ := p.exists_realizes h.isSaturated aleph0_lt_univ.le (lift_mk_lt_lift_univ _)
      (mk_lt_univ ↥(⋃ i, Set.range ((σ i₀).symm ∘ c i)))
    refine hk s hs ⟨σ i₀ ∘ x, fun i hi => ?_⟩
    have h₁ := (hx.realize_iff _ _ fun z => Set.mem_iUnion.2 ⟨i, z, rfl⟩).1 (hmem i hi)
    rwa [(σ i₀).sameType _ ψ, Sum.comp_elim, show σ i₀ ∘ (σ i₀).symm ∘ c i = c i from
      funext fun z => (σ i₀).apply_symm_apply _] at h₁
  -- but it is algebraic over `C` and a chain of realizations of `p`
  obtain ⟨s, hs, hsD⟩ := p.exists_isChain hψ h.isSaturated aleph0_lt_univ.le
    (W₀ := C ∪ Set.range δ.rep) (mk_lt_univ _)
  refine hinf (mem_aclEq_of_isChain h (W₀ := C ∪ Set.range δ.rep) Set.subset_union_left hp
    (Hyperimaginary.hasRepIn_of_forall_rep_mem fun i => .inr ⟨i, rfl⟩) hs
      ⟨hδ, (Set.finite_singleton δ).subset ?_⟩)
  rintro _ ⟨τ, hτ, rfl⟩
  refine (hδσ τ).2 fun c' => hsD _ _ fun x hx => ?_
  have hτx : τ ∘ x = x := funext fun i => fixesAll_image_ofElem_iff.1 hτ _ (.inr ⟨x, hx, i, rfl⟩)
  rw [τ.sameType (Sum.elim x c') ψ, Sum.comp_elim, hτx]

/-- **Thorn-forking by a stable formula.** Let `ψ(x; y)` be a stable formula in an arbitrary theory.
If `a` satisfies `ψ(x; d)`, where `d` is a tuple from `B`, and if `ψ(x; d)` divides over `C`, then
the type of `a` over `B` thorn-forks over `C`. -/
theorem typeThornForks_of_divides {T : L.Theory} [Nonempty 𝕄] [𝕄 ⊨ T]
    (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] {a : Fin m → 𝕄} {B C : Set 𝕄}
    [Small.{l} C] {ψ : L.Formula (Fin m ⊕ Fin n)} (hψ : T.IsStableFormula ψ) {d : Fin n → 𝕄}
    (hdB : ∀ i, d i ∈ B) (ha : ψ.Realize (Sum.elim a d)) (hd : ψ.Divides d C) :
    L.TypeThornForks a B C := by
  by_contra hna
  obtain ⟨p, hpB, hpC⟩ := exists_globalType_not_thornForks hna
  exact GlobalType.not_divides_of_contains h hpC hψ ((hpB.realize_iff ψ d hdB).2 ha) hd

/-- **In a stable theory a type that forks also thorn-forks.** Here `a` is a finite tuple in a
monster model of a stable theory in a small language, and `C` is a small set. -/
theorem TypeForks.typeThornForks {T : L.Theory} (hT : T.IsStable) [Nonempty 𝕄] [𝕄 ⊨ T]
    (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] {a : Fin m → 𝕄} {B C : Set 𝕄}
    [Small.{l} C] (hf : L.TypeForks a B C) : L.TypeThornForks a B C := by
  by_contra hna
  obtain ⟨p, hpB, hpC⟩ := exists_globalType_not_thornForks hna
  obtain ⟨κ, -, _, _, _⟩ := h.exists_bigMonster aleph0_lt_univ (lift_mk_lt_lift_univ L.Symbols)
    (A := C) (mk_lt_univ _)
  obtain ⟨n, φ, b, hbB, hφ, hforks⟩ := hf
  obtain ⟨r, K, ψ, d, hd, hcov⟩ := forks_iff_exists_divides.1 hforks
  -- a realization of `p` over all parameters satisfies one of the formulas that divide over `C`
  obtain ⟨x, hx⟩ := p.exists_realizes h.isSaturated aleph0_lt_univ.le (lift_mk_lt_lift_univ _)
    (mk_lt_univ ↥(Set.range b ∪ ⋃ j, Set.range (d j)))
  obtain ⟨j, hj⟩ := hcov x ((hx.realize_iff φ b fun i => .inl ⟨i, rfl⟩).1
    ((hpB.realize_iff φ b hbB).2 hφ))
  exact GlobalType.not_divides_of_contains h hpC (hT m _ (ψ j))
    ((hx.realize_iff _ _ fun i => .inr (Set.mem_iUnion.2 ⟨j, i, rfl⟩)).2 hj) (hd j)

/-- **In a stable theory thorn-forking is the same as forking** (Onshuus, Corollary 5.1.3). -/
theorem Theory.IsStable.typeThornForks_iff_typeForks {T : L.Theory} (hT : T.IsStable) [Nonempty 𝕄]
    [𝕄 ⊨ T] (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] {a : Fin m → 𝕄}
    {B C : Set 𝕄} [Small.{l} B] [Small.{l} C] : L.TypeThornForks a B C ↔ L.TypeForks a B C :=
  ⟨TypeThornForks.typeForks h, TypeForks.typeThornForks hT h⟩

/-! ### Example: pure sets -/

section Equality

variable {𝕄 : Type (l + 1)} [Language.empty.Structure 𝕄]

/-- In a large pure set every injective map on a small subset extends to an automorphism. -/
private theorem exists_equiv_of_injOn [Infinite 𝕄] (h : Language.empty.IsMonster univ.{l, l + 1} 𝕄)
    {X : Set 𝕄} [Small.{l} X] {g : 𝕄 → 𝕄} (hg : Set.InjOn g X) :
    ∃ σ : 𝕄 ≃[Language.empty] 𝕄, ∀ x ∈ X, σ x = g x := by
  obtain ⟨σ, hσ⟩ := extend_function_of_lt ⟨X.domRestrict g, hg.injective⟩
    ((mk_lt_univ X).trans_le (h.isSaturated.le_mk aleph0_lt_univ.le)) ⟨_root_.Equiv.refl 𝕄⟩
  exact ⟨StrongHomClass.toEquiv σ, fun x hx => hσ ⟨x, hx⟩⟩

/-- In a large pure set an element outside of the small set `B` has infinitely many conjugates
over `B`. -/
private theorem infinite_orbit [Infinite 𝕄] (h : Language.empty.IsMonster univ.{l, l + 1} 𝕄)
    {B : Set 𝕄} [Small.{l} B] {x : 𝕄} (hx : x ∉ B) :
    {y | ∃ σ : 𝕄 ≃[Language.empty] 𝕄, (∀ b ∈ B, σ b = b) ∧ σ x = y}.Infinite := by
  classical
  have hB : (Bᶜ : Set 𝕄).Infinite := fun hfin => by
    have := hfin.to_subtype
    refine (h.isSaturated.le_mk aleph0_lt_univ.le).not_gt ?_
    rw [← mk_univ, ← Set.union_compl_self B]
    exact mk_lt_univ _
  refine hB.mono fun y hy => ⟨StrongHomClass.toEquiv (Equiv.swap x y), fun b hb => ?_,
    Equiv.swap_apply_left x y⟩
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hb)) fun e => hy (e ▸ hb)

/-- **Thorn-forking in pure sets.** Let `𝕄` be an infinite monster model in the empty language. Then
the type of `a` over `B` thorn-forks over `C` if and only if some member of `a` lies in `B` and not
in `C`. -/
theorem typeThornForks_empty_iff [Infinite 𝕄] (h : Language.empty.IsMonster univ.{l, l + 1} 𝕄)
    [Small.{l} α] {a : α → 𝕄} {B C : Set 𝕄} [Small.{l} B] [Small.{l} C] :
    Language.empty.TypeThornForks a B C ↔ ∃ i, a i ∈ B ∧ a i ∉ C := by
  classical
  constructor
  swap
  · rintro ⟨i, hB, hC⟩
    exact typeThornForks_of_term (.var i) (fun _ hσ => hσ _ hB) (infinite_orbit h hC)
  rintro ⟨Ψ, hΨ, hdiv, hcov⟩
  by_contra! hBC
  have := hΨ.to_subtype
  choose D hD hS using fun ψ : Ψ => (ImaginaryFormula.thornDivides_iff h).1 (hdiv ψ ψ.2)
  have (ψ : Ψ) : Small.{l} (D ψ) :=
    have := (hD ψ).to_subtype
    inferInstance
  -- move `a` over `B` away from the parameters `d`
  obtain ⟨σ, hσ, hσW⟩ := h.exists_fixesAll_finite_orbit (Hyperimaginary.ofElem '' B)
    (Set.range a) (⋃ ψ : Ψ, Set.range ψ.1.param.rep)
  obtain ⟨ψ, hψ, hψa⟩ := hcov σ hσ
  simp only [fixesAll_image_ofElem_iff] at hσ hσW
  obtain ⟨hinf, k, hk⟩ := hS ⟨ψ, hψ⟩
  rw [← Set.image_union] at hinf hk
  generalize hD' : C ∪ D ⟨ψ, hψ⟩ = D' at hinf hk
  have : Small.{l} D' := hD' ▸ inferInstance
  have hr (q) (hq : ψ.param.rep q ∈ Set.range (σ ∘ a)) : ψ.param.rep q ∈ D' := by
    obtain ⟨i, hi⟩ := hq
    have hiB : a i ∈ B := by_contra fun hiB => infinite_orbit h hiB
      (hσW _ ⟨i, rfl⟩ (Set.mem_iUnion.2 ⟨⟨ψ, hψ⟩, q, hi.symm⟩))
    rw [← hi, Function.comp_apply, hσ _ hiB, ← hD']
    exact .inl (hBC i hiB)
  -- `k` different conjugates `τ i (d)` of `d`, and a copy `π ∘ σ ∘ a` of `σ ∘ a` away from them
  let c := hinf.natEmbedding
  choose τ hτ hτc using fun n => (c n).2
  have := ψ.isImaginary.1
  obtain ⟨π, hπ, hπQ⟩ := h.exists_fixesAll_finite_orbit (Hyperimaginary.ofElem '' D')
    (Set.range (σ ∘ a)) (⋃ i : Fin k, Set.range (τ i ∘ ψ.param.rep))
  refine hk (fun i => τ i) (fun i => hτ i) (fun i j hij => Fin.ext (c.injective
    (Subtype.ext ((hτc i).symm.trans (hij.trans (hτc j)))))) ⟨π ∘ σ ∘ a, fun i => ?_⟩
  simp only [fixesAll_image_ofElem_iff] at hτ hπ hπQ
  -- an automorphism that maps `σ ∘ a` to `π ∘ σ ∘ a` and `d` to `τ i (d)`
  let g (z : 𝕄) : 𝕄 := if z ∈ Set.range (σ ∘ a) then π z else τ i z
  have hg (q) : g (ψ.param.rep q) = τ i (ψ.param.rep q) := by
    by_cases hq : ψ.param.rep q ∈ Set.range (σ ∘ a)
    · exact (ite_eq_left hq).trans ((hπ _ (hr q hq)).trans (hτ i _ (hr q hq)).symm)
    · exact ite_eq_right hq
  have hne {z : 𝕄} (hz : z ∈ Set.range (σ ∘ a)) {q} (hq : ψ.param.rep q ∉ Set.range (σ ∘ a)) :
      π z ≠ τ i (ψ.param.rep q) := by
    intro hzq
    have hzD : z ∈ D' := by_contra fun hzD => infinite_orbit h hzD
      (hπQ z hz (hzq ▸ Set.mem_iUnion.2 ⟨i, q, rfl⟩))
    rw [hπ z hzD, ← hτ i z hzD] at hzq
    exact hq ((τ i).injective hzq ▸ hz)
  have hinj : Set.InjOn g (Set.range (σ ∘ a) ∪ Set.range ψ.param.rep) := by
    intro z hz w hw hzw
    by_cases hza : z ∈ Set.range (σ ∘ a) <;> by_cases hwa : w ∈ Set.range (σ ∘ a)
    · simp only [g, ite_eq_left hza, ite_eq_left hwa] at hzw
      exact π.injective hzw
    · obtain ⟨q, rfl⟩ := hw.resolve_left hwa
      simp only [g, ite_eq_left hza, ite_eq_right hwa] at hzw
      exact (hne hza hwa hzw).elim
    · obtain ⟨q, rfl⟩ := hz.resolve_left hza
      simp only [g, ite_eq_right hza, ite_eq_left hwa] at hzw
      exact (hne hwa hza hzw.symm).elim
    · simp only [g, ite_eq_right hza, ite_eq_right hwa] at hzw
      exact (τ i).injective hzw
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_injOn h hinj
  have h₁ := (ψ.holds_map_comp ρ (σ ∘ a)).2 hψa
  rw [show ρ ∘ σ ∘ a = π ∘ σ ∘ a from
    funext fun j => (hρ _ (.inl ⟨j, rfl⟩)).trans (ite_eq_left ⟨j, rfl⟩)] at h₁
  exact (ψ.holds_map_congr (Hyperimaginary.map_congr fun q =>
    (hρ _ (.inr ⟨q, rfl⟩)).trans (hg q)) _).1 h₁

end Equality

/-! ### Example: equivalence relations -/

/-- **Thorn-forking by an equivalence relation.** Let `d` be an imaginary: the class of a finite
subtuple `a ∘ f` of the tuple `a`. If `d` is fixed by the automorphisms over `B` and has infinitely
many conjugates over `C`, then the type of `a` over `B` thorn-forks over `C`: it contains the
formula "the subtuple `x ∘ f` lies in the class `d`", which strongly divides over `C`. -/
theorem typeThornForks_of_class {S : HyperSort.{u, v, l + 1, l} L 𝕄} {a : α → 𝕄} {B C : Set 𝕄}
    (f : S.Index → α) (hS : (Hyperimaginary.of S (a ∘ f)).IsImaginary)
    (hB : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ b ∈ B, σ b = b) → S.rel (σ ∘ a ∘ f) (a ∘ f))
    (hC : ((Hyperimaginary.of S (a ∘ f)).conjugates (Hyperimaginary.ofElem '' C)).Infinite) :
    L.TypeThornForks a B C := by
  have : Finite S.Index := hS.1
  let ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α := ⟨.of S (a ∘ f), hS,
    Formula.iInf fun i : S.Index => (Term.var (Sum.inl (f i))).equal (Term.var (Sum.inr i))⟩
  have hψ (σ : 𝕄 ≃[L] 𝕄) (x : α → 𝕄) :
      (ψ.map σ).Holds x ↔ Hyperimaginary.of S (x ∘ f) = ψ.param.map σ := by
    have hx (b : S.Index → 𝕄) : ψ.formula.Realize (Sum.elim x b) ↔ x ∘ f = b :=
      Formula.realize_iInf.trans ((forall_congr' fun _ => Formula.realize_equal).trans
        funext_iff.symm)
    exact ⟨fun ⟨b, hb, h⟩ => (congrArg _ ((hx b).1 h)).trans hb, fun h => ⟨_, h, (hx _).2 rfl⟩⟩
  refine ⟨{ψ}, Set.finite_singleton _, ?_, fun σ hσ => ⟨ψ, rfl, ?_⟩⟩
  · rintro _ rfl
    refine ⟨∅, Set.finite_empty, by simp, by rwa [Set.union_empty], 2, fun σ _ hinj ⟨x, hx⟩ => ?_⟩
    exact zero_ne_one (hinj (((hψ _ x).1 (hx 0)).symm.trans ((hψ _ x).1 (hx 1))))
  · refine (hψ (Equiv.refl L 𝕄) _).2 ?_
    rw [Hyperimaginary.map_refl]
    exact Hyperimaginary.of_eq_of.2 (hB σ (fixesAll_image_ofElem_iff.1 hσ))

section Classes

/-- The relation symbols of the language `classLang`: one symbol with two places. -/
inductive ClassRel : ℕ → Type
  /-- The relation "`x` and `y` are in the same class". -/
  | sameClass : ClassRel 2

/-- The language with one relation symbol, which has two places. -/
def classLang : Language.{0, 0} := ⟨fun _ => Empty, ClassRel⟩

/-- The relation symbol of the language `classLang`. -/
def sameClassSymb : classLang.Relations 2 := ClassRel.sameClass

variable {I J : Type (l + 1)}

/-- The set `I × J` with the equivalence relation "the first coordinates are equal". For large sets
`I` and `J` this is a monster model of its theory, but we do not need this: the theorems below are
true for all infinite sets `I` and `J`. -/
instance : classLang.Structure (I × J) where
  funMap f := nomatch f
  RelMap := fun | .sameClass, x => (x 0).1 = (x 1).1

/-- A permutation that respects the classes is an automorphism. -/
private def classEquiv (e : I × J ≃ I × J) (he : ∀ x y, (e x).1 = (e y).1 ↔ x.1 = y.1) :
    I × J ≃[classLang] I × J where
  toEquiv := e
  map_fun' f := nomatch f
  map_rel' := fun | .sameClass, x => he (x 0) (x 1)

private theorem fst_eq_iff (σ : I × J ≃[classLang] I × J) (x y : I × J) :
    (σ x).1 = (σ y).1 ↔ x.1 = y.1 :=
  σ.map_rel sameClassSymb ![x, y]

private theorem definable_sameClass : (∅ : Set (I × J)).Definable classLang
    {x : PUnit.{l + 1} ⊕ PUnit.{l + 1} → I × J | (x (.inl ⟨⟩)).1 = (x (.inr ⟨⟩)).1} := by
  refine Set.empty_definable_iff.2 ⟨sameClassSymb.formula₂ (.var (.inl ⟨⟩)) (.var (.inr ⟨⟩)), ?_⟩
  ext x
  exact (Formula.realize_rel₂ (M := I × J) (R := sameClassSymb) (t₁ := .var (.inl PUnit.unit))
    (t₂ := .var (.inr PUnit.unit)) (v := x)).symm

/-- The sort of the classes of the equivalence relation. -/
private def classSort : HyperSort.{0, 0, l + 1, l} classLang (I × J) where
  Index := PUnit
  rel :=
    { r := fun x y => (x ⟨⟩).1 = (y ⟨⟩).1
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ }
  typeDefinable := definable_sameClass.typeDefinable

/-- **An equivalence relation with infinitely many classes.** If `a` and `b` are in the same class,
then the type of `a` over `b` thorn-forks over the empty set. -/
theorem typeThornForks_class [Infinite I] {a b : I × J} (hab : a.1 = b.1) :
    classLang.TypeThornForks (fun _ : Fin 1 => a) {b} ∅ := by
  classical
  refine typeThornForks_of_class (S := classSort) (fun _ => 0)
    ⟨inferInstanceAs (Finite PUnit), definable_sameClass⟩ (fun σ hσ => ?_) ?_
  · exact ((fst_eq_iff σ a b).2 hab).trans ((congrArg Prod.fst (hσ b rfl)).trans hab.symm)
  · -- the classes are conjugate
    let e (i : I) : I × J ≃[classLang] I × J :=
      classEquiv ((Equiv.swap a.1 i).prodCongr (_root_.Equiv.refl J)) fun x y =>
        (Equiv.swap a.1 i).injective.eq_iff
    refine Set.infinite_of_injective_forall_mem
      (f := fun i : I => (Hyperimaginary.of classSort fun _ => a).map (e i)) (fun i i' h => ?_)
        fun i => ⟨e i, by simp [FixesAll], rfl⟩
    have h₁ : Equiv.swap a.1 i a.1 = Equiv.swap a.1 i' a.1 := Hyperimaginary.of_eq_of.1 h
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_left] at h₁

/-- **Imaginary parameters are needed.** Let all classes be infinite, let `a ≠ b`, and let `Ψ` be a
finite set of formulas `ψ(x, d)` that thorn-divide over the empty set, where the parameters `d` are
tuples of elements, that is, classes modulo equality. Then the type of `a` over `b` has a
realization `σ a` that satisfies no formula from `Ψ`. So such formulas do not show that this type
thorn-forks over the empty set. -/
theorem exists_forall_not_holds_of_rel_eq_bot [Infinite J] {a b : I × J} (hab : a ≠ b)
    {Ψ : Set (ImaginaryFormula.{0, 0, l, 0} classLang (I × J) (Fin 1))} (hΨ : Ψ.Finite)
    (hreal : ∀ ψ ∈ Ψ, ψ.param.sort.rel = ⊥) (hdiv : ∀ ψ ∈ Ψ, ψ.ThornDivides ∅) :
    ∃ σ : I × J ≃[classLang] I × J, σ b = b ∧ ∀ ψ ∈ Ψ, ¬ψ.Holds fun _ => σ a := by
  classical
  have hclass (i : I) {V : Set (I × J)} (hV : V.Finite) : {j : J | (i, j) ∉ V}.Infinite :=
    (hV.preimage (f := Prod.mk i) (Prod.mk_right_injective i).injOn).infinite_compl
  -- exchanging two elements of one class is an automorphism
  let sw (x y : I × J) (hxy : x.1 = y.1) : I × J ≃[classLang] I × J :=
    classEquiv (Equiv.swap x y) (by
      have h₁ (z : I × J) : (Equiv.swap x y z).1 = z.1 := by
        rw [Equiv.swap_apply_def]
        split_ifs with hx hy
        exacts [hx ▸ hxy.symm, hy ▸ hxy, rfl]
      intro z w
      rw [h₁, h₁])
  -- an element `a'` of the class of `a` that does not occur in the parameters
  have hfin (e : Hyperimaginary.{0, 0, l + 1, l} classLang (I × J)) (he : e.IsImaginary) :
      (Set.range e.rep).Finite :=
    have := he.1
    Set.finite_range _
  obtain ⟨j', hj'⟩ := (hclass a.1 (V := {a, b} ∪ ⋃ ψ ∈ Ψ, Set.range ψ.param.rep)
    ((Set.toFinite _).union (hΨ.biUnion fun ψ _ => hfin _ ψ.isImaginary))).nonempty
  refine ⟨sw a (a.1, j') rfl, Equiv.swap_apply_of_ne_of_ne hab.symm fun h =>
    hj' (.inl (.inr h.symm)), fun ψ hψ hψa => ?_⟩
  rw [show sw a (a.1, j') rfl a = (a.1, j') from Equiv.swap_apply_left _ _] at hψa
  obtain ⟨E, hE, hEi, hinf, k, hk⟩ := hdiv ψ hψ
  rw [Set.empty_union] at hinf hk
  let D : Set (I × J) := ⋃ e ∈ E, Set.range e.rep
  have hD : D.Finite := hE.biUnion fun e he => hfin e (hEi e he)
  have hfix {σ : I × J ≃[classLang] I × J} (hσ : ∀ z ∈ D, σ z = z) : FixesAll σ E := fun e he =>
    (Hyperimaginary.hasRepIn_of_forall_rep_mem fun i =>
      Set.mem_biUnion he (Set.mem_range_self i)).map_eq_self hσ
  -- a conjugate `τ d` of `d` over `E` with a member `r` that does not lie in `D`
  obtain ⟨τ, hτ, q, hq⟩ : ∃ τ : I × J ≃[classLang] I × J, FixesAll τ E ∧
      ∃ q, τ (ψ.param.rep q) ∉ D := by
    by_contra! hno
    have := hD.to_subtype
    have := ψ.isImaginary.1
    refine hinf ((Set.finite_range fun y : ψ.param.sort.Index → D =>
      Hyperimaginary.of ψ.param.sort fun q => (y q : I × J)).subset ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨fun q => ⟨_, hno τ hτ q⟩, (Hyperimaginary.map_eq_of _ _).symm⟩
  generalize hr : τ (ψ.param.rep q) = r at hq
  -- replace `r` by other elements of its class
  let s := (hclass r.1 (hD.insert (τ (a.1, j')))).natEmbedding
  refine hk (fun i => (sw r (r.1, (s i).1) rfl).comp τ) (fun i => (hfix fun z hz => ?_).comp hτ)
    (fun i i' h => ?_) ⟨fun _ => τ (a.1, j'), fun i => ?_⟩
  · exact Equiv.swap_apply_of_ne_of_ne (fun e => hq (e ▸ hz)) fun e => (s i).2 (.inr (e ▸ hz))
  · have h₁ := Hyperimaginary.of_eq_of.1
      ((Hyperimaginary.map_eq_of _ _).symm.trans (h.trans (Hyperimaginary.map_eq_of _ _)))
    rw [hreal ψ hψ] at h₁
    have h₂ : Equiv.swap r (r.1, (s i).1) (τ (ψ.param.rep q)) =
      Equiv.swap r (r.1, (s i').1) (τ (ψ.param.rep q)) := congrFun h₁ q
    rw [hr, Equiv.swap_apply_left, Equiv.swap_apply_left] at h₂
    exact Fin.ext (s.injective (Subtype.ext (congrArg Prod.snd h₂)))
  · have h₁ := (ψ.holds_map_comp ((sw r (r.1, (s i).1) rfl).comp τ) fun _ => (a.1, j')).2 hψa
    refine (iff_of_eq (congrArg _ (funext fun _ => ?_))).1 h₁
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hj' (.inr (Set.mem_biUnion hψ ⟨q, ?_⟩)))
      fun h => (s i).2 (.inl h.symm)
    exact τ.injective (hr.trans h.symm)

end Classes

end FirstOrder.Language
