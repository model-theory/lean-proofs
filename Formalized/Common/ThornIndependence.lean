module

public import Formalized.Common.ThornForking
import Formalized.Common.DefinableGroupFamily
import Formalized.Common.Hyperimaginary.Forking
import Formalized.Common.Hyperimaginary.Orbits
import Formalized.Common.Hyperimaginary.Small
import Formalized.Common.Monster.Size
import Mathlib.Data.Set.Finite.Lattice

/-!
# Thorn-forking and the algebraic closure of imaginaries

The definition of thorn-forking in `Formalized.Common.ThornForking` is the one of A. Onshuus. It
speaks about formulas. H. Adler, *A geometric introduction to forking and thorn-forking*, J. Math.
Log. 9 (2009), 1–20, Section 4, defines thorn-forking independence by the algebraic closure in
`T^eq` alone. Here we show that both definitions agree.

Let `𝕄` be a monster model in `Type (l + 1)`; small sets are those that are in bijection with a type
in `Type l` (see `Formalized.Common.Hyperimaginary`). Let `A`, `B` and `C` be sets of imaginaries.

* `A` and `B` are *M-dividing independent* over `C` if `acl(A ∪ C') ∩ acl(B ∪ C') = acl(C')` for all
  sets `C'` with `C ⊆ C' ⊆ acl(B ∪ C)`.
* `A` and `B` are *thorn-forking independent* over `C` if for every set `B' ⊇ B` there is a set `A'`
  with the same type over `B ∪ C` as `A` such that `A'` and `B'` are M-dividing independent over
  `C`.

## Main definitions

* `FirstOrder.Language.aclEq`: the algebraic closure of a set of imaginaries in `𝕄^eq`.
* `FirstOrder.Language.MDividingIndependent`, `FirstOrder.Language.ThornIndependent`: the two
  relations above. As in `FirstOrder.Language.Independent` the base is the second argument.
* `FirstOrder.Language.Hyperimaginary.prod`: several hyperimaginaries as one.
* `FirstOrder.Language.Hyperimaginary.HasRepIn`: a hyperimaginary has a representative in a given
  set of elements.

## Main results

* `FirstOrder.Language.thornIndependent_iff_not_thornForksOver`,
  `FirstOrder.Language.thornIndependent_iff_not_typeThornForks`: `a` and `B` are thorn-forking
  independent over `C` if and only if the type of `a` over `B ∪ C` does not thorn-fork over `C`. The
  first theorem is for sets `B` and `C` of imaginaries, the second one for sets of elements. See
  Remark 4.6 to Corollary 4.8 in the preprint of Adler's paper of 13 February 2007.
* `FirstOrder.Language.exists_thornDivides`: the connection between algebraic closure and
  formulas. If an imaginary `e` is algebraic over `a` and `S`, but not over `S`, then `a` satisfies
  a formula that thorn-divides over every subset of `S`.
* `FirstOrder.Language.exists_fixesAll_forall_not_holds`: extension. Let `W` be a small set. A type
  that does not thorn-fork over `C` has a realization that satisfies no formula with parameters from
  `W` which thorn-divides over `C`.
* `FirstOrder.Language.exists_finite_subset_conjugates`: the algebraic closure has finite character.
* `FirstOrder.Language.hasRepIn_of_mem_aclEq`: an imaginary that is algebraic over a small
  elementary substructure has a representative in it.
* `FirstOrder.Language.Hyperimaginary.IsImaginary.prod`: finitely many imaginaries, taken as one,
  are an imaginary. So one imaginary parameter is enough in the definition of thorn-forking.
-/

@[expose] public section

universe u v w l u₁

open Cardinal

namespace FirstOrder.Language

/-! ### Representatives, and several hyperimaginaries as one -/

section General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {e : Hyperimaginary.{u, v, w, l} L M}
  {W W' : Set M}

namespace Hyperimaginary

/-- The hyperimaginary `e` **has a representative in** the set `W` of elements: it is the class of a
tuple of elements of `W`. -/
def HasRepIn (e : Hyperimaginary.{u, v, w, l} L M) (W : Set M) : Prop :=
  ∃ b : e.sort.Index → M, (∀ i, b i ∈ W) ∧ of e.sort b = e

theorem hasRepIn_of_forall_rep_mem (h : ∀ i, e.rep i ∈ W) : e.HasRepIn W := ⟨e.rep, h, e.of_rep⟩

theorem hasRepIn_ofElem {x : M} (hx : x ∈ W) :
    (ofElem x : Hyperimaginary.{u, v, w, l} L M).HasRepIn W :=
  ⟨fun _ => x, fun _ => hx, rfl⟩

theorem HasRepIn.mono (h : e.HasRepIn W) (hW : W ⊆ W') : e.HasRepIn W' :=
  let ⟨b, hb, hbe⟩ := h
  ⟨b, fun i => hW (hb i), hbe⟩

/-- An automorphism that fixes all elements of `W` fixes the hyperimaginaries that have a
representative in `W`. -/
theorem HasRepIn.map_eq_self (h : e.HasRepIn W) {σ : M ≃[L] M} (hσ : ∀ x ∈ W, σ x = x) :
    e.map σ = e := by
  obtain ⟨b, hb, hbe⟩ := h
  rw [← hbe, map_of, show σ ∘ b = b from funext fun i => hσ _ (hb i)]

end Hyperimaginary

/-- A nonempty set of finite tuples that is definable over an elementary substructure `N` contains a
tuple of elements of `N`. -/
theorem ElementarySubstructure.exists_mem_of_definable (N : L.ElementarySubstructure M) {ι : Type*}
    [Finite ι] {Y : Set (ι → M)} (hY : (N : Set M).Definable L Y) (hne : Y.Nonempty) :
    ∃ y ∈ Y, ∀ i, y i ∈ N := by
  obtain ⟨k, c, φ, hc, hφ⟩ := hY.exists_formula_fin
  obtain ⟨y, hy⟩ := hne
  let c' : Fin k → N := fun i => ⟨c i, hc i⟩
  -- the formula that says that the set is not empty
  let χ : L.Formula (Fin k) := (φ.relabel Sum.swap).iExs ι
  have hχ : χ.Realize (N.subtype ∘ c') := by
    refine Formula.realize_iExs.2 ⟨y, ?_⟩
    rw [Formula.realize_relabel, Sum.elim_swap]
    exact (hφ y).2 hy
  obtain ⟨z, hz⟩ := Formula.realize_iExs.1 ((N.subtype.map_formula χ c').1 hχ)
  refine ⟨fun i => z i, (hφ _).1 ?_, fun i => (z i).2⟩
  have := (N.subtype.map_formula _ _).2 hz
  rwa [Formula.realize_relabel, Sum.comp_elim, Sum.elim_swap] at this

variable {I : Type l}

/-- The product of the equivalence relations of several sorts of hyperimaginaries. -/
def HyperSort.prod (S : I → HyperSort.{u, v, w, l} L M) : HyperSort.{u, v, w, l} L M where
  Index := Σ i, (S i).Index
  rel :=
    { r := fun x y => ∀ i, (S i).rel (fun j => x ⟨i, j⟩) fun j => y ⟨i, j⟩
      iseqv := ⟨fun _ i => (S i).rel.refl _, fun h i => (S i).rel.symm (h i),
        fun h h' i => (S i).rel.trans (h i) (h' i)⟩ }
  typeDefinable := by
    have : {x : (Σ i, (S i).Index) ⊕ (Σ i, (S i).Index) → M |
        ∀ i, (S i).rel (fun j => x (.inl ⟨i, j⟩)) fun j => x (.inr ⟨i, j⟩)} =
        ⋂ i, (· ∘ Sum.map (Sigma.mk i) (Sigma.mk i)) ⁻¹'
          {x | (S i).rel (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      rfl
    exact this ▸ .iInter fun i => (S i).typeDefinable.preimage_comp _

namespace Hyperimaginary

/-- **Several hyperimaginaries as one**: the class of the long tuple that consists of
representatives of the hyperimaginaries `s i`, modulo the product of the equivalence relations. -/
noncomputable def prod (s : I → Hyperimaginary.{u, v, w, l} L M) :
    Hyperimaginary.{u, v, w, l} L M :=
  of (.prod fun i => (s i).sort) fun p => (s p.1).rep p.2

variable {s : I → Hyperimaginary.{u, v, w, l} L M}

/-- Two automorphisms have the same effect on `prod s` if and only if they have the same effect on
every `s i`. -/
theorem prod_map_eq_iff {σ τ : M ≃[L] M} :
    (prod s).map σ = (prod s).map τ ↔ ∀ i, (s i).map σ = (s i).map τ := by
  unfold prod
  rw [map_of, map_of, of_eq_of]
  refine forall_congr' fun i => ?_
  rw [map_eq_of, map_eq_of, of_eq_of]
  rfl

/-- Finitely many imaginaries, taken as one, are an imaginary. -/
theorem IsImaginary.prod [Finite I] (hs : ∀ i, (s i).IsImaginary) : (prod s).IsImaginary := by
  have := fun i => (hs i).1
  refine ⟨inferInstanceAs (Finite (Σ i, (s i).sort.Index)), ?_⟩
  have : {x : (Σ i, (s i).sort.Index) ⊕ (Σ i, (s i).sort.Index) → M |
      ∀ i, (s i).sort.rel (fun j => x (.inl ⟨i, j⟩)) fun j => x (.inr ⟨i, j⟩)} =
      ⋂ i, (· ∘ Sum.map (Sigma.mk i) (Sigma.mk i)) ⁻¹'
        {x | (s i).sort.rel (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rfl
  exact this ▸ Set.definable_iInter_of_finite fun i => (hs i).2.preimage_comp _

theorem HasRepIn.prod (hs : ∀ i, (s i).HasRepIn W) : (prod s).HasRepIn W := by
  choose b hb hbs using hs
  exact ⟨fun p => b p.1 p.2, fun p => hb _ _, of_eq_of.2 fun i =>
    of_eq_of.1 ((hbs i).trans (s i).of_rep.symm)⟩

end Hyperimaginary

end General

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄] {α : Type u₁}
  {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄} {A A' B C S : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}

/-! ### The algebraic closure -/

namespace Hyperimaginary

/-- If all automorphisms over `A'` fix the members of `A`, then the conjugates over `A'` are
conjugates over `A`. -/
theorem conjugates_subset (h : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A' → FixesAll σ A) :
    e.conjugates A' ⊆ e.conjugates A := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨σ, h σ hσ, rfl⟩

/-- The larger the set `A`, the fewer conjugates over `A`. -/
theorem conjugates_anti (h : A ⊆ A') : e.conjugates A' ⊆ e.conjugates A :=
  conjugates_subset fun _ hσ => hσ.mono h

/-- A member of `A` is its only conjugate over `A`. -/
theorem finite_conjugates_of_mem (he : e ∈ A) : (e.conjugates A).Finite := by
  refine (Set.finite_singleton e).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact hσ e he

theorem map_image_ofElem_range (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄) :
    map σ '' (ofElem '' Set.range a : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) =
      ofElem '' Set.range (σ ∘ a) := by
  rw [Set.image_image, Set.range_comp, Set.image_image]
  rfl

end Hyperimaginary

/-- The **algebraic closure** in `𝕄^eq` of the set `A` of imaginaries: the imaginaries that have
only finitely many conjugates over `A`. -/
def aclEq (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) :
    Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄) :=
  {e | e.IsImaginary ∧ (e.conjugates A).Finite}

theorem aclEq_mono (h : A ⊆ A') : aclEq A ⊆ aclEq A' := fun _ he =>
  ⟨he.1, he.2.subset (Hyperimaginary.conjugates_anti h)⟩

theorem subset_aclEq (hA : ∀ e ∈ A, e.IsImaginary) : A ⊆ aclEq A := fun e he =>
  ⟨hA e he, Hyperimaginary.finite_conjugates_of_mem he⟩

/-! ### Formulas and automorphisms -/

/-- An automorphism `σ` maps the solutions of `ψ(x, d)` to the solutions of `ψ(x, σ d)`. -/
theorem ImaginaryFormula.holds_map_comp (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) (σ : 𝕄 ≃[L] 𝕄)
    (a : α → 𝕄) : (ψ.map σ).Holds (σ ∘ a) ↔ ψ.Holds a := by
  obtain ⟨χ, hχ, hχ'⟩ := ψ.exists_formula
  rw [hχ, hχ', ← Sum.comp_elim]
  exact (σ.sameType _ χ).symm

/-- The set of the solutions of `ψ(x, d)` is definable over every small set that contains the
members of a representative of `d`. -/
theorem ImaginaryFormula.definable_setOf_holds (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α]
    (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) {W : Set 𝕄} [Small.{l} W]
    (hW : ψ.param.HasRepIn W) : W.Definable L {a | ψ.Holds a} := by
  obtain ⟨χ, hχ, -⟩ := ψ.exists_formula
  refine h.definable_of_invariant_of_small aleph0_lt_univ.le (mk_lt_univ _)
    (lift_mk_lt_lift_univ _) ?_ fun σ hσ a ha => ?_
  · simp only [hχ]
    exact χ.definable_realize_sumElim _
  · have h₁ := (ψ.holds_map_comp σ a).2 ha
    have h₂ : ψ.param.map σ = ψ.param.map (Equiv.refl L 𝕄) :=
      (hW.map_eq_self hσ).trans ψ.param.map_refl.symm
    exact (ψ.holds_map_comp (Equiv.refl L 𝕄) (σ ∘ a)).1 ((ψ.holds_map_congr h₂ (σ ∘ a)).1 h₁)

/-! ### Algebraic dependence is seen by a formula -/

/-- **Compactness.** Let `t` be a family of hyperimaginaries. If the imaginary `t none` has only
finitely many conjugates over the tuple `a` and the other members of `t`, then this is seen by one
formula `Θ` that is true for `a` and `t`. -/
private theorem exists_definable_bound (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α]
    {I : Type l} (t : Option I → Hyperimaginary.{u, v, l + 1, l} L 𝕄) (ht : (t none).IsImaginary)
    {a : α → 𝕄} (hfin : ((t none).conjugates
      (Hyperimaginary.ofElem '' Set.range a ∪ Set.range fun i => t (some i))).Finite) :
    ∃ (m : ℕ) (Θ : Set (α ⊕ (Σ o, (t o).sort.Index) → 𝕄)),
      (∅ : Set 𝕄).Definable L Θ ∧ Sum.elim a (fun p => (t p.1).rep p.2) ∈ Θ ∧
      ∀ (x : α → 𝕄) (y : Fin (m + 1) → (Σ o, (t o).sort.Index) → 𝕄),
        (∀ j, Sum.elim x (y j) ∈ Θ) →
        (∀ j i, (t (some i)).sort.rel (fun q => y j ⟨some i, q⟩) fun q => y 0 ⟨some i, q⟩) →
        ∃ j j', j ≠ j' ∧ (t none).sort.rel (fun q => y j ⟨none, q⟩) fun q => y j' ⟨none, q⟩ := by
  classical
  let K := Σ o, (t o).sort.Index
  let p₀ : α ⊕ K → 𝕄 := Sum.elim a fun p => (t p.1).rep p.2
  let m := hfin.toFinset.card
  let Γ := {Θ : Set (α ⊕ K → 𝕄) // (∅ : Set 𝕄).Definable L Θ ∧ p₀ ∈ Θ}
  -- the conditions on `m + 1` copies of the family `t` that contradict each other
  let X : (Γ ⊕ (Fin (m + 1) × I)) ⊕ {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} →
      Set (α ⊕ Fin (m + 1) × K → 𝕄) :=
    Sum.elim (Sum.elim (fun Θ => {v | ∀ j, v ∘ Sum.map id (Prod.mk j) ∈ Θ.1})
      fun p => {v | (t (some p.2)).sort.rel (fun q => v (.inr (p.1, ⟨some p.2, q⟩)))
        fun q => v (.inr (0, ⟨some p.2, q⟩))})
      fun p => {v | ¬(t none).sort.rel (fun q => v (.inr (p.1.1, ⟨none, q⟩)))
        fun q => v (.inr (p.1.2, ⟨none, q⟩))}
  have hempty : ¬(⋂ i, X i).Nonempty := by
    rintro ⟨v, hv⟩
    rw [Set.mem_iInter] at hv
    have hσ (j : Fin (m + 1)) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ z, σ (p₀ z) = v (Sum.map id (Prod.mk j) z) := by
      refine h.exists_equiv_of_sameType (b := v ∘ Sum.map id (Prod.mk j))
        (lift_mk_lt_lift_univ _) ?_
      rw [← sameTypeOver_empty_iff, sameTypeOver_iff_forall_definable]
      intro Y hY
      refine ⟨fun hp => hv (.inl (.inl ⟨Y, hY, hp⟩)) j, fun hvY => by_contra fun hp =>
        hv (.inl (.inl ⟨Yᶜ, hY.compl, hp⟩)) j hvY⟩
    choose σ hσ using hσ
    have hrep (j : Fin (m + 1)) (o : Option I) :
        σ j ∘ (t o).rep = fun q => v (.inr (j, ⟨o, q⟩)) := funext fun q => hσ j (.inr ⟨o, q⟩)
    -- the automorphisms `σ j` give `m + 1` conjugates of `t none`
    have hmem (j : Fin (m + 1)) : (t none).map ((σ 0).symm.comp (σ j)) ∈ (t none).conjugates
        (Hyperimaginary.ofElem '' Set.range a ∪ Set.range fun i => t (some i)) := by
      refine ⟨_, fixesAll_union.2 ⟨fixesAll_image_ofElem_iff.2 ?_, ?_⟩, rfl⟩
      · rintro _ ⟨i, rfl⟩
        have h₁ : σ j (a i) = v (.inl i) := hσ j (.inl i)
        have h₂ : σ 0 (a i) = v (.inl i) := hσ 0 (.inl i)
        rw [Equiv.comp_apply, h₁, ← h₂, (σ 0).symm_apply_apply]
      · rintro _ ⟨i, rfl⟩
        rw [← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff, Hyperimaginary.map_eq_of,
          Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of, hrep, hrep]
        exact hv (.inl (.inr (j, i)))
    have hinj : Function.Injective fun j : Fin (m + 1) =>
        (⟨_, hfin.mem_toFinset.2 (hmem j)⟩ : hfin.toFinset) := by
      intro j j' hjj'
      by_contra hne
      have h₀ : (t none).map ((σ 0).symm.comp (σ j)) = (t none).map ((σ 0).symm.comp (σ j')) :=
        congrArg Subtype.val hjj'
      rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map] at h₀
      have h₂ := Hyperimaginary.map_injective _ h₀
      rw [Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of, hrep,
        hrep] at h₂
      exact hv (.inr ⟨(j, j'), hne⟩) h₂
    have := Fintype.card_le_of_injective _ hinj
    simp [m] at this
  obtain ⟨F, hF⟩ : ∃ F : Finset _, ¬(⋂ i ∈ F, X i).Nonempty := by
    by_contra! hno
    refine hempty (h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le
      (A := (∅ : Set 𝕄)) (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ hno)
    rintro ((Θ | p) | p)
    · have : X (.inl (.inl Θ)) = ⋂ j : Fin (m + 1), (· ∘ Sum.map id (Prod.mk j)) ⁻¹' Θ.1 := by
        ext v
        simp only [Set.mem_iInter, Set.mem_preimage]
        rfl
      rw [this]
      exact (Set.definable_iInter_of_finite fun j => Θ.2.1.preimage_comp _).typeDefinable
    · let f : (t (some p.2)).sort.Index ⊕ (t (some p.2)).sort.Index → α ⊕ Fin (m + 1) × K :=
        Sum.elim (fun q => .inr (p.1, ⟨some p.2, q⟩)) fun q => .inr (0, ⟨some p.2, q⟩)
      exact (t (some p.2)).sort.typeDefinable.preimage_comp f
    · let f : (t none).sort.Index ⊕ (t none).sort.Index → α ⊕ Fin (m + 1) × K :=
        Sum.elim (fun q => .inr (p.1.1, ⟨none, q⟩)) fun q => .inr (p.1.2, ⟨none, q⟩)
      exact (ht.2.compl.preimage_comp f).typeDefinable
  refine ⟨m, ⋂ Θ ∈ F.toLeft.toLeft, Θ.1, Set.definable_biInter_finset (fun Θ => Θ.2.1) _,
    Set.mem_iInter₂.2 fun Θ _ => Θ.2.2, fun x y hxy hrel => ?_⟩
  by_contra! hno
  refine hF ⟨Sum.elim x fun p => y p.1 p.2, Set.mem_iInter₂.2 ?_⟩
  rintro ((Θ | p) | p) hi
  · intro j
    have := Set.mem_iInter₂.1 (hxy j) Θ (by simpa using hi)
    convert this using 1
    funext z
    rcases z with z | z <;> rfl
  · exact hrel p.1 p.2
  · exact hno p.1.1 p.1.2 p.2

/-- If the imaginary `t none` is algebraic over the tuple `a` and the other members of the finite
family `t` of imaginaries, then `a` satisfies a formula `ψ(x, d)`, where `d` consists of the members
of `t`, that strongly divides over every set `S` that contains the other members of `t` and over
which `t none` is not algebraic. -/
private theorem exists_stronglyDivides (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α]
    {I : Type l} [Finite I] (t : Option I → Hyperimaginary.{u, v, l + 1, l} L 𝕄)
    (ht : ∀ o, (t o).IsImaginary) {a : α → 𝕄} (hfin : ((t none).conjugates
      (Hyperimaginary.ofElem '' Set.range a ∪ Set.range fun i => t (some i))).Finite) :
    ∃ ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α, ψ.param = .prod t ∧ ψ.Holds a ∧
      ∀ S : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄), (∀ i, t (some i) ∈ S) →
        ((t none).conjugates S).Infinite → ψ.StronglyDivides S := by
  classical
  obtain ⟨m, Θ, hΘ, haΘ, hbound⟩ := exists_definable_bound h t (ht none) hfin
  obtain ⟨θ, rfl⟩ := Set.empty_definable_iff.1 hΘ
  refine ⟨⟨.prod t, .prod ht, θ⟩, rfl, ⟨_, rfl, haΘ⟩, fun S hS hinf => ⟨fun hfin' => ?_, ?_⟩⟩
  · -- `d` has infinitely many conjugates, because `t none` has
    have := hfin'.to_subtype
    choose σ hσ hσd using fun d' : (Hyperimaginary.prod t).conjugates S => d'.2
    refine hinf ((Set.finite_range fun d' => (t none).map (σ d')).subset ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨⟨_, τ, hτ, rfl⟩, Hyperimaginary.prod_map_eq_iff.1 (hσd ⟨_, τ, hτ, rfl⟩) none⟩
  · refine ⟨m + 1, fun σ hσ hinj => ?_⟩
    rintro ⟨x, hx⟩
    choose y hy hxy using hx
    -- the representatives `y j` of the conjugates of `d`
    have hy' (j : Fin (m + 1)) (o : Option I) :
        (t o).sort.rel (fun q => y j ⟨o, q⟩) (σ j ∘ (t o).rep) :=
      Hyperimaginary.of_eq_of.1 ((hy j).trans (Hyperimaginary.map_of (σ j) _ _)) o
    have hfix (j : Fin (m + 1)) (i : I) : (t (some i)).map (σ j) = t (some i) := hσ j _ (hS i)
    obtain ⟨j, j', hne, hjj'⟩ := hbound x y hxy fun j i => by
      have h₁ (j : Fin (m + 1)) :
          (t (some i)).sort.rel (fun q => y j ⟨some i, q⟩) (t (some i)).rep :=
        (t (some i)).sort.rel.trans (hy' j (some i)) (Hyperimaginary.map_eq_self_iff.1 (hfix j i))
      exact (t (some i)).sort.rel.trans (h₁ j) ((t (some i)).sort.rel.symm (h₁ 0))
    refine hne (hinj (Hyperimaginary.prod_map_eq_iff.2 ?_))
    rintro (_ | i)
    · rw [Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of]
      exact (t none).sort.rel.trans ((t none).sort.rel.symm (hy' j none))
        ((t none).sort.rel.trans hjj' (hy' j' none))
    · rw [hfix, hfix]

/-- A small set is the range of a family that is indexed by a type in `Type l`. -/
private theorem exists_range_eq {X : Type*} (S : Set X) [Small.{l} S] :
    ∃ (I : Type l) (s : I → X), Set.range s = S ∧ (S.Finite → Finite I) :=
  ⟨Shrink.{l} S, fun i => ((equivShrink S).symm i).1,
    ((equivShrink S).symm.surjective.range_comp _).trans Subtype.range_coe,
    fun hS => have := hS.to_subtype; .of_equiv _ (equivShrink S)⟩

/-- **Finite character of the algebraic closure.** If the imaginary `e` is algebraic over the tuple
`a` and the small set `S`, then it is algebraic over `a` and a finite subset of `S`. -/
theorem exists_finite_subset_conjugates (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α]
    [Small.{l} S] (he : e.IsImaginary) {a : α → 𝕄}
    (hfin : (e.conjugates (Hyperimaginary.ofElem '' Set.range a ∪ S)).Finite) :
    ∃ E ⊆ S, E.Finite ∧ (e.conjugates (Hyperimaginary.ofElem '' Set.range a ∪ E)).Finite := by
  classical
  obtain ⟨I, s, rfl, -⟩ := exists_range_eq.{l} S
  obtain ⟨m, Θ, hΘ, haΘ, hbound⟩ := exists_definable_bound h (fun o => o.elim e s) he hfin
  obtain ⟨V, hV⟩ := hΘ.exists_finset_congr
  -- the indices that occur in `Θ`
  let I₀ : Finset I := V.biUnion fun z => match z with
    | .inl _ => ∅
    | .inr ⟨none, _⟩ => ∅
    | .inr ⟨some i, _⟩ => {i}
  refine ⟨s '' I₀, Set.image_subset_range _ _, I₀.finite_toSet.image s, by_contra fun hinf => ?_⟩
  let c := (show (e.conjugates _).Infinite from hinf).natEmbedding
  choose σ hσ hσc using fun n => (c n).2
  -- copies of `e` and `s`, where only the members of `s` with indices in `I₀` are moved
  let y (j : Fin (m + 1)) : (Σ o : Option I, (o.elim e s).sort.Index) → 𝕄 := fun p =>
    match p with
    | ⟨none, q⟩ => σ j (e.rep q)
    | ⟨some i, q⟩ => if i ∈ I₀ then σ j ((s i).rep q) else (s i).rep q
  have hrel (j : Fin (m + 1)) (i : I) :
      (s i).sort.rel (fun q => y j ⟨some i, q⟩) (s i).rep := by
    by_cases hi : i ∈ I₀
    · have h₀ : (fun q => y j ⟨some i, q⟩ : (s i).sort.Index → 𝕄) = σ j ∘ (s i).rep :=
        funext fun q => ite_eq_left hi
      exact (iff_of_eq (congrArg (fun z => (s i).sort.rel z (s i).rep) h₀)).2
        (Hyperimaginary.map_eq_self_iff.1 (hσ j _ (.inr ⟨i, hi, rfl⟩)))
    · have h₀ : (fun q => y j ⟨some i, q⟩ : (s i).sort.Index → 𝕄) = (s i).rep :=
        funext fun q => ite_eq_right hi
      exact (iff_of_eq (congrArg (fun z => (s i).sort.rel z (s i).rep) h₀)).2
        ((s i).sort.rel.refl _)
  have hmem (j : Fin (m + 1)) : Sum.elim a (y j) ∈ Θ := by
    refine (hV _ _ fun z hz => ?_).1 ((hΘ.equiv_comp_mem_iff (σ j) (by simp) _).2 haΘ)
    rcases z with i | ⟨_ | i, q⟩
    · exact fixesAll_image_ofElem_iff.1 (fixesAll_union.1 (hσ j)).1 _ ⟨i, rfl⟩
    · rfl
    · have hi : i ∈ I₀ := Finset.mem_biUnion.2 ⟨_, hz, by simp⟩
      exact (ite_eq_left hi).symm
  obtain ⟨j, j', hne, hjj'⟩ := hbound a y hmem fun j i =>
    (s i).sort.rel.trans (hrel j i) ((s i).sort.rel.symm (hrel 0 i))
  refine hne (Fin.ext (c.injective (Subtype.ext ?_)))
  rw [← hσc, ← hσc, Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of]
  exact hjj'

/-- **Algebraic dependence gives a formula that thorn-divides.** Let the imaginary `e` be algebraic
over the tuple `a` and the small set `S` of imaginaries, but not over `S`. Then `a` satisfies a
formula `ψ(x, d)` that thorn-divides over every subset of `S`. The parameter `d` consists of members
of `S ∪ {e}`. -/
theorem exists_thornDivides (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α] [Small.{l} S]
    (hS : ∀ s ∈ S, s.IsImaginary) {a : α → 𝕄}
    (ha : e ∈ aclEq (Hyperimaginary.ofElem '' Set.range a ∪ S)) (he : e ∉ aclEq S) :
    ∃ (I : Type l) (d : I → Hyperimaginary.{u, v, l + 1, l} L 𝕄)
      (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α), (∀ i, d i ∈ insert e S) ∧ ψ.param = .prod d ∧
        ψ.Holds a ∧ ∀ C ⊆ S, ψ.ThornDivides C := by
  obtain ⟨E, hES, hE, hfin⟩ := exists_finite_subset_conjugates h ha.1 ha.2
  have := hE.to_subtype
  obtain ⟨I, s, rfl, hI⟩ := exists_range_eq.{l} E
  have := hI hE
  have hs (i : I) : s i ∈ S := hES ⟨i, rfl⟩
  obtain ⟨ψ, hψ, hψa, hψS⟩ := exists_stronglyDivides h (fun o => o.elim e s)
    (by rintro (_ | i); exacts [ha.1, hS _ (hs i)]) hfin
  refine ⟨Option I, _, ψ, ?_, hψ, hψa, fun C hC => ⟨Set.range s, hE, ?_,
    hψS _ (fun i => .inr ⟨i, rfl⟩) (Set.Infinite.mono (Hyperimaginary.conjugates_anti
      (Set.union_subset hC hES)) fun hfin' => he ⟨ha.1, hfin'⟩)⟩⟩
  · rintro (_ | i)
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (hs i)]
  · rintro _ ⟨i, rfl⟩
    exact hS _ (hs i)

/-! ### Elementary substructures and the algebraic closure -/

/-- Let `N` be a small elementary substructure of `𝕄` that contains representatives of all members
of `A`. Then it contains representatives of all imaginaries that are algebraic over `A`. -/
theorem hasRepIn_of_mem_aclEq (h : L.IsMonster univ.{l, l + 1} 𝕄) (N : L.ElementarySubstructure 𝕄)
    [Small.{l} N] (hA : ∀ s ∈ A, s.HasRepIn (N : Set 𝕄)) (he : e ∈ aclEq A) :
    e.HasRepIn (N : Set 𝕄) := by
  obtain ⟨he, hfin⟩ := he
  have := he.1
  -- the set `Y` of the representatives of the conjugates of `e` over `N`
  let O := e.conjugates (Hyperimaginary.ofElem '' (N : Set 𝕄))
  have hO : O ⊆ e.conjugates A := Hyperimaginary.conjugates_subset fun σ hσ s hs =>
    (hA s hs).map_eq_self (fixesAll_image_ofElem_iff.1 hσ)
  have := (hfin.subset hO).to_subtype
  choose σ hσ hσe using fun e' : O => e'.2
  let Y : Set (e.sort.Index → 𝕄) := ⋃ e', {y | e.sort.rel y (σ e' ∘ e.rep)}
  have hYmem (y : e.sort.Index → 𝕄) : y ∈ Y ↔ Hyperimaginary.of e.sort y ∈ O := by
    refine Set.mem_iUnion.trans ⟨fun ⟨e', hy⟩ => ?_, fun hy => ⟨⟨_, hy⟩, ?_⟩⟩
    · exact ⟨σ e', hσ e', (e.map_eq_of _).trans (Hyperimaginary.of_eq_of.2 hy).symm⟩
    · exact Hyperimaginary.of_eq_of.1 ((hσe ⟨_, hy⟩).symm.trans (e.map_eq_of _))
  -- it is definable over `N`, so it has a member `y` from `N`
  have hY : (N : Set 𝕄).Definable L Y := by
    refine h.definable_of_invariant aleph0_lt_univ.le (mk_lt_univ _)
      (Set.definable_iUnion_of_finite fun e' =>
        (he.definable_rel_right _).mono (Set.subset_univ _)) fun τ hτ y hy => ?_
    rw [hYmem] at hy ⊢
    obtain ⟨ρ, hρ, hy⟩ := hy
    refine ⟨τ.comp ρ, (fixesAll_image_ofElem_iff.2 hτ).comp hρ, ?_⟩
    rw [← Hyperimaginary.map_map, hy, Hyperimaginary.map_of]
  obtain ⟨y, hy, hyN⟩ := N.exists_mem_of_definable hY ⟨e.rep, (hYmem _).2
    ⟨Equiv.refl L 𝕄, fixesAll_refl _, by rw [Hyperimaginary.map_refl, Hyperimaginary.of_rep]⟩⟩
  -- the class of `y` is a conjugate of `e` over `N`, and it is fixed by the automorphisms over `N`
  obtain ⟨ρ, hρ, hρy⟩ := (hYmem _).1 hy
  have hy' : (Hyperimaginary.of e.sort y).HasRepIn (N : Set 𝕄) := ⟨y, hyN, rfl⟩
  exact ⟨y, hyN, Hyperimaginary.map_injective ρ
    ((hy'.map_eq_self (fixesAll_image_ofElem_iff.1 hρ)).trans hρy.symm)⟩

/-! ### Extension -/

/-- **Extension.** Suppose that the type of the tuple `a` over the small set `B` of imaginaries does
not thorn-fork over `C`. Let `W` be a small set of elements. Then this type has a realization
`σ ∘ a` that satisfies no formula `ψ(x, d)` such that `ψ(x, d)` thorn-divides over `C` and `d` has a
representative in `W`. -/
theorem exists_fixesAll_forall_not_holds (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α]
    [Small.{l} B] {a : α → 𝕄} (ha : ¬ThornForksOver a B C) (W : Set 𝕄) [Small.{l} W] :
    ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ B ∧ ∀ ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α,
      ψ.ThornDivides C → ψ.param.HasRepIn W → ¬ψ.Holds (σ ∘ a) := by
  classical
  let V : Set 𝕄 := Set.range a ∪ ⋃ e : B, Set.range e.1.rep
  have hV : ∀ e ∈ B, Set.range e.rep ⊆ V := fun e he =>
    (Set.subset_iUnion (fun e : B => Set.range e.1.rep) ⟨e, he⟩).trans Set.subset_union_right
  let r (i : α) : V := ⟨a i, .inl ⟨i, rfl⟩⟩
  -- the conditions on the image of `V` under `σ`
  let X : Option {ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α // ψ.ThornDivides C ∧
      ψ.param.HasRepIn W} → Set (V → 𝕄) := fun o =>
    o.elim {x | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ B ∧ ∀ w : V, σ w = x w}
      fun ψ => (· ∘ r) ⁻¹' {x | ψ.1.Holds x}ᶜ
  obtain ⟨x, hx⟩ : (⋂ o, X o).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le
      (A := (V ∪ W : Set 𝕄)) (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (_ | ⟨ψ, -, hψW⟩)
      · exact (h.typeDefinable_setOf_conjugate hV).mono Set.subset_union_left
      · exact ((((ψ.definable_setOf_holds h hψW).mono
          Set.subset_union_right).compl).preimage_comp r).typeDefinable
    · -- finitely many conditions can be satisfied, because the type does not thorn-fork
      by_contra hno
      refine ha ⟨_, s.eraseNone.finite_toSet.image Subtype.val, ?_, fun σ hσ => ?_⟩
      · rintro _ ⟨ψ, -, rfl⟩
        exact ψ.2.1
      · by_contra! hσ'
        refine hno ⟨fun w => σ w, Set.mem_iInter₂.2 ?_⟩
        rintro (_ | ψ) hψ
        · exact ⟨σ, hσ, fun _ => rfl⟩
        · exact hσ' ψ.1 ⟨ψ, Finset.mem_coe.2 (Finset.mem_eraseNone.2 hψ), rfl⟩
  rw [Set.mem_iInter] at hx
  obtain ⟨σ, hσ, hσx⟩ := hx none
  refine ⟨σ, hσ, fun ψ hψ hψW => ?_⟩
  rw [show σ ∘ a = x ∘ r from funext fun i => hσx (r i)]
  exact hx (some ⟨ψ, hψ, hψW⟩)

/-! ### Independence by the algebraic closure -/

/-- The sets `A` and `B` of imaginaries are **M-dividing independent** over the set `C`: for all
sets `C'` with `C ⊆ C' ⊆ acl(B ∪ C)` the intersection of `acl(A ∪ C')` and `acl(B ∪ C')` is
`acl(C')`. As usual, only small sets `C'` are considered. -/
def MDividingIndependent (A C B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : Prop :=
  ∀ C' : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄), Small.{l} C' → C ⊆ C' → C' ⊆ aclEq (B ∪ C) →
    aclEq (A ∪ C') ∩ aclEq (B ∪ C') = aclEq C'

/-- The sets `A` and `B` of imaginaries are **thorn-forking independent** over the set `C`, in the
sense of Adler: for all small sets `B' ⊇ B` of imaginaries there is a set `σ(A)` with the same type
over `B ∪ C` as `A` such that `σ(A)` and `B'` are M-dividing independent over `C`. -/
def ThornIndependent (A C B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : Prop :=
  ∀ B' : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄), Small.{l} B' → (∀ e ∈ B', e.IsImaginary) →
    B ⊆ B' → ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (B ∪ C) ∧
      MDividingIndependent (Hyperimaginary.map σ '' A) C B'

/-- If a tuple `a` is thorn-forking independent of `B` over `C`, then its type over `B ∪ C` does not
thorn-fork over `C`. This is true in every structure. -/
theorem ThornIndependent.not_thornForksOver [Small.{l} B] [Small.{l} C]
    (hB : ∀ e ∈ B, e.IsImaginary) (hC : ∀ e ∈ C, e.IsImaginary) {a : α → 𝕄}
    (ha : ThornIndependent (Hyperimaginary.ofElem '' Set.range a) C B) :
    ¬ThornForksOver a (B ∪ C) C := by
  rintro ⟨Ψ, hΨ, hdiv, hcov⟩
  have := hΨ.to_subtype
  choose E hE hEi hS using fun ψ : Ψ => hdiv ψ ψ.2
  have (ψ : Ψ) : Small.{l} (E ψ) :=
    have := (hE ψ).to_subtype
    inferInstance
  -- `B'` contains the parameters `d` and the sets `E` that show that the formulas thorn-divide
  obtain ⟨σ, hσ, hM⟩ := ha (B ∪ ⋃ ψ : Ψ, (E ψ ∪ {ψ.1.param})) inferInstance (by
    rintro e (he | he)
    · exact hB e he
    · obtain ⟨ψ, he | rfl⟩ := Set.mem_iUnion.1 he
      exacts [hEi ψ e he, ψ.1.isImaginary]) Set.subset_union_left
  obtain ⟨ψ, hψ, hψa⟩ := hcov σ hσ
  obtain ⟨hinf, k, hk⟩ := hS ⟨ψ, hψ⟩
  have key := hM (C ∪ E ⟨ψ, hψ⟩) inferInstance Set.subset_union_left (by
    rintro e (he | he)
    · exact ⟨hC e he, Hyperimaginary.finite_conjugates_of_mem (.inr he)⟩
    · exact ⟨hEi _ e he, Hyperimaginary.finite_conjugates_of_mem
        (.inl (.inr (Set.mem_iUnion.2 ⟨⟨ψ, hψ⟩, .inl he⟩)))⟩)
  refine hinf (key.subset ⟨⟨ψ.isImaginary, by_contra fun hinf' => ?_⟩, ψ.isImaginary,
    Hyperimaginary.finite_conjugates_of_mem
      (.inl (.inr (Set.mem_iUnion.2 ⟨⟨ψ, hψ⟩, .inr rfl⟩)))⟩).2
  -- if `d` is not algebraic over `σ ∘ a` and `C ∪ E`, then `σ ∘ a` satisfies infinitely many
  -- conjugates of `ψ(x, d)`
  rw [Hyperimaginary.map_image_ofElem_range] at hinf'
  let c := (show (ψ.param.conjugates _).Infinite from hinf').natEmbedding
  choose τ hτ hτc using fun n => (c n).2
  refine hk (fun i => τ i) (fun i => (hτ i).mono Set.subset_union_right) (fun i j hij => ?_)
    ⟨σ ∘ a, fun i => ?_⟩
  · exact Fin.ext (c.injective (Subtype.ext ((hτc i).symm.trans (hij.trans (hτc j)))))
  · have h₁ := (ψ.holds_map_comp (τ i) (σ ∘ a)).2 hψa
    rwa [show τ i ∘ σ ∘ a = σ ∘ a from funext fun j =>
      fixesAll_image_ofElem_iff.1 (fixesAll_union.1 (hτ i)).1 _ ⟨j, rfl⟩] at h₁

/-- If the type of the tuple `a` over `B ∪ C` does not thorn-fork over `C`, then `a` is
thorn-forking independent of `B` over `C`. -/
theorem thornIndependent_of_not_thornForksOver (h : L.IsMonster univ.{l, l + 1} 𝕄)
    [Small.{l} L.Symbols] [Small.{l} α] [Small.{l} B] [Small.{l} C] {a : α → 𝕄}
    (ha : ¬ThornForksOver a (B ∪ C) C) :
    ThornIndependent (Hyperimaginary.ofElem '' Set.range a) C B := by
  intro B' _ hB' hBB'
  -- a small elementary substructure `N` with representatives of the members of `B'` and `C`
  obtain ⟨N, hN, hN'⟩ := h.isSaturated.exists_elementarySubstructure aleph0_lt_univ
    (lift_mk_lt_lift_univ L.Symbols) (A := ⋃ e : ↥(B' ∪ C), Set.range e.1.rep) (mk_lt_univ _)
  have : Small.{l} N := small_iff_mk_lt_univ.2 hN'
  have hBN : ∀ s ∈ B' ∪ C, s.HasRepIn (N : Set 𝕄) := fun s hs =>
    Hyperimaginary.hasRepIn_of_forall_rep_mem fun i => hN (Set.mem_iUnion.2 ⟨⟨s, hs⟩, i, rfl⟩)
  obtain ⟨σ, hσ, hσN⟩ := exists_fixesAll_forall_not_holds h ha (N : Set 𝕄)
  refine ⟨σ, hσ, fun C' _ hCC' hC' => Set.Subset.antisymm ?_
    (Set.subset_inter (aclEq_mono Set.subset_union_right) (aclEq_mono Set.subset_union_right))⟩
  rintro e ⟨hea, heB⟩
  by_contra he
  -- otherwise `σ ∘ a` satisfies a formula over `N` that thorn-divides over `C`
  have hCN : ∀ s ∈ C', s.HasRepIn (N : Set 𝕄) := fun s hs => hasRepIn_of_mem_aclEq h N hBN (hC' hs)
  have heN : e.HasRepIn (N : Set 𝕄) := hasRepIn_of_mem_aclEq h N (by
    rintro s (hs | hs)
    exacts [hBN s (.inl hs), hCN s hs]) heB
  rw [Hyperimaginary.map_image_ofElem_range] at hea
  obtain ⟨I, d, ψ, hd, hψd, hψa, hψ⟩ := exists_thornDivides h (fun s hs => (hC' hs).1) hea he
  refine hσN ψ (hψ C hCC') (hψd ▸ .prod fun i => ?_) hψa
  rcases hd i with hi | hi
  exacts [hi ▸ heN, hCN _ hi]

/-- **The two definitions of thorn-forking agree.** Let `a` be a small tuple of elements and let `B`
and `C` be small sets of imaginaries. Then `a` and `B` are thorn-forking independent over `C` in the
sense of Adler if and only if the type of `a` over `B ∪ C` does not thorn-fork over `C` in the sense
of Onshuus. -/
theorem thornIndependent_iff_not_thornForksOver (h : L.IsMonster univ.{l, l + 1} 𝕄)
    [Small.{l} L.Symbols] [Small.{l} α] [Small.{l} B] [Small.{l} C]
    (hB : ∀ e ∈ B, e.IsImaginary) (hC : ∀ e ∈ C, e.IsImaginary) {a : α → 𝕄} :
    ThornIndependent (Hyperimaginary.ofElem '' Set.range a) C B ↔ ¬ThornForksOver a (B ∪ C) C :=
  ⟨fun ha => ha.not_thornForksOver hB hC, thornIndependent_of_not_thornForksOver h⟩

/-- **The two definitions of thorn-forking agree**, for sets `B` and `C` of elements. -/
theorem thornIndependent_iff_not_typeThornForks (h : L.IsMonster univ.{l, l + 1} 𝕄)
    [Small.{l} L.Symbols] [Small.{l} α] {a : α → 𝕄} {B C : Set 𝕄} [Small.{l} B] [Small.{l} C] :
    ThornIndependent (L := L) (Hyperimaginary.ofElem '' Set.range a) (Hyperimaginary.ofElem '' C)
      (Hyperimaginary.ofElem '' B) ↔ ¬L.TypeThornForks a (B ∪ C) C := by
  have (D : Set 𝕄) (e : Hyperimaginary.{u, v, l + 1, l} L 𝕄) (he : e ∈ Hyperimaginary.ofElem '' D) :
      e.IsImaginary := by
    obtain ⟨x, -, rfl⟩ := he
    exact Hyperimaginary.isImaginary_ofElem x
  rw [thornIndependent_iff_not_thornForksOver h (this B) (this C), TypeThornForks, Set.image_union]

end FirstOrder.Language
