module

public import Formalized.Common.Forking
public import Formalized.Common.Monster
import Formalized.Common.Monster.Types
import Formalized.Common.NSOP1.Basic
import Formalized.Vendor.PaperLib.GroupTheory.NeumannSeparation
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Weak elimination of imaginaries

An *imaginary element* of a structure `M` is the class of a tuple of `M` modulo an equivalence
relation that is definable without parameters. A theory has *weak elimination of imaginaries* if
for every imaginary element `e` there is a finite tuple `c` of elements of the model such that `e`
is definable over `c` and the entries of `c` are algebraic over `e`.

* `FirstOrder.Language.Theory.HasWeakEliminationOfImaginaries`: the definition. It is written
  without the structure `M^eq`: for each class `X` of a definable equivalence relation there is a
  formula `φ(x; z)` such that the number of the tuples `c` with `X = φ(M; c)` is finite, but not
  zero.
* `FirstOrder.Language.IsMonster.exists_formula_of_finite_orbit`: in a monster model such a formula
  exists if there is a tuple `c` with the following two properties, which say that the class is
  definable over `c` and that `c` is algebraic over the class. Every automorphism that fixes `c`
  preserves the class, and `c` has only finitely many images under the automorphisms that preserve
  the class.
* `FirstOrder.Language.Theory.hasWeakEliminationOfImaginaries_of_isMonster`: so it is enough to
  find such tuples in monster models.
* `FirstOrder.Language.IsMonster.exists_tuple_of_forall_sameTypeOver`: there is such a tuple if all
  tuples with the same type as `a` over some set of algebraic elements are equivalent to `a`.
* `FirstOrder.Language.IsMonster.exists_equiv_forall_notMem`: Neumann's lemma for the automorphisms
  that preserve the class of `a`.

**This is the usual definition.** Let `E(x, y)` define an equivalence relation, let `X` be the class
of `a`, and let `e` be this class as an imaginary element. If there are only finitely many `c` with
`X = φ(M; c)`, then this finite set of tuples is definable over `e`. So its members are algebraic
over `e`, and `e` is definable over each of them. Conversely, let `e` be definable over `c`, and let
`c` be algebraic over `e`. Then `X = ψ(M; c)` for a formula `ψ(x; z)`, and there is a formula
`χ(z; x)` such that `χ(M; a')` is for all `a'` in `X` the same finite set, which contains `c`. Now
`φ(x; z) = ψ(x; z) ∧ χ(z; x)` has the required property.
-/

@[expose] public section

universe u v w

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- The theory `T` has **weak elimination of imaginaries**. Let `M` be a model of `T`, let
`E(x, y)` be a formula that defines an equivalence relation on the `n`-tuples of `M`, and let `a` be
an `n`-tuple. Then there is a formula `φ(x; z)` such that the class of `a` is the set `φ(M; c)` for
at least one tuple `c` of elements of `M`, but only for finitely many.

The models lie in the universe of the language. By the Löwenheim–Skolem theorem this is no
restriction. -/
def Theory.HasWeakEliminationOfImaginaries (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (n : ℕ)
    (E : L.Formula (Fin n ⊕ Fin n)),
    (Equivalence fun a b : Fin n → M => E.Realize (Sum.elim a b)) → ∀ a : Fin n → M,
      ∃ (k : ℕ) (φ : L.Formula (Fin n ⊕ Fin k)),
        {c : Fin k → M | {x : Fin n → M | φ.Realize (Sum.elim x c)} =
          {x : Fin n → M | E.Realize (Sum.elim a x)}}.Nonempty ∧
        {c : Fin k → M | {x : Fin n → M | φ.Realize (Sum.elim x c)} =
          {x : Fin n → M | E.Realize (Sum.elim a x)}}.Finite

namespace IsMonster

variable {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]

/-- If all images of the tuple `x` under the automorphisms that fix `c` satisfy `θ(y; d)`, then this
formula follows from a formula `χ(y; c)` that `x` satisfies. -/
theorem exists_formula_forall_imp (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) {n k l : ℕ}
    {x : Fin n → 𝕄} {c : Fin k → 𝕄} {d : Fin l → 𝕄} {θ : L.Formula (Fin n ⊕ Fin l)}
    (hθ : ∀ σ : 𝕄 ≃[L] 𝕄, σ ∘ c = c → θ.Realize (Sum.elim (σ ∘ x) d)) :
    ∃ χ : L.Formula (Fin n ⊕ Fin k), χ.Realize (Sum.elim x c) ∧
      ∀ y : Fin n → 𝕄, χ.Realize (Sum.elim y c) → θ.Realize (Sum.elim y d) := by
  classical
  by_contra! H
  -- a tuple with the same type over `c` as `x` that does not satisfy `θ(y; d)`
  have hswap {m : ℕ} (χ : L.Formula (Fin n ⊕ Fin m)) (f : Fin m → Fin k ⊕ Fin l) (y : Fin n → 𝕄) :
      (χ.relabel (Sum.elim Sum.inr (Sum.inl ∘ f))).Realize (Sum.elim (Sum.elim c d) y) ↔
        χ.Realize (Sum.elim y (Sum.elim c d ∘ f)) := by
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.elim_comp_inr, ← Function.comp_assoc,
      Sum.elim_comp_inl]
  obtain ⟨y, hy⟩ := h.isSaturated.exists_realize_of_small hκ
    (lift_mk_lt_of_finite (ι := Fin k ⊕ Fin l) hκ) (lift_mk_lt_of_finite (ι := Fin n) hκ)
    (Sum.elim c d)
    ((fun χ : L.Formula (Fin n ⊕ Fin k) => χ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))) ''
        {χ | χ.Realize (Sum.elim x c)} ∪
      {(θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).not}) fun s hs => by
    have hs' : ∀ ψ : s, ψ.1 ≠ (θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).not →
        ∃ χ : L.Formula (Fin n ⊕ Fin k), χ.Realize (Sum.elim x c) ∧
          χ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) = ψ.1 := fun ψ hψ =>
      (hs ψ.2).resolve_right hψ
    choose! χ hχ hχ' using hs'
    obtain ⟨y, hy, hθy⟩ := H (Formula.iInf fun ψ : {ψ : s //
      ψ.1 ≠ (θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).not} => χ ψ.1)
      (BoundedFormula.realize_iInf.2 fun ψ => hχ _ ψ.2)
    refine ⟨y, fun ψ hψ => ?_⟩
    by_cases e : ψ = (θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).not
    · rw [e, Formula.realize_not, hswap, Sum.elim_comp_inr]
      exact hθy
    · rw [← show _ = ψ from hχ' ⟨ψ, hψ⟩ e, hswap, Sum.elim_comp_inl]
      exact BoundedFormula.realize_iInf.1 hy ⟨⟨ψ, hψ⟩, e⟩
  have hyθ := hy _ (.inr rfl)
  rw [Formula.realize_not, hswap, Sum.elim_comp_inr] at hyθ
  have hxy : L.SameType (Sum.elim x c) (Sum.elim y c) := .of_forall_imp fun χ hχ => by
    have := hy _ (.inl ⟨χ, hχ, rfl⟩)
    rwa [hswap, Sum.elim_comp_inl] at this
  obtain ⟨σ, hσ⟩ := h.exists_equiv_of_sameType
    (lift_mk_lt_of_finite (ι := Fin n ⊕ Fin k) hκ) hxy
  refine hyθ ?_
  have := hθ σ (funext fun i => hσ (.inr i))
  rwa [show σ ∘ x = y from funext fun i => hσ (.inl i)] at this

/-- **The criterion in a monster model.** Let `E(x, y)` define an equivalence relation. Suppose that
every automorphism that fixes the tuple `c` maps `a` to an equivalent tuple, and that `c` has only
finitely many images under those automorphisms that map `a` to an equivalent tuple. Then there is a
formula `φ(x; z)` such that the class of `a` is equal to `φ(𝕄; c)`, and there are only finitely many
tuples `c'` for which it is equal to `φ(𝕄; c')`. -/
theorem exists_formula_of_finite_orbit (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) {n k : ℕ}
    {E : L.Formula (Fin n ⊕ Fin n)}
    (hE : Equivalence fun a b : Fin n → 𝕄 => E.Realize (Sum.elim a b)) {a : Fin n → 𝕄}
    {c : Fin k → 𝕄} (h₁ : ∀ σ : 𝕄 ≃[L] 𝕄, σ ∘ c = c → E.Realize (Sum.elim a (σ ∘ a)))
    (h₂ : {d | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ ∘ c = d}.Finite) :
    ∃ φ : L.Formula (Fin n ⊕ Fin k),
      {x : Fin n → 𝕄 | φ.Realize (Sum.elim x c)} = {x : Fin n → 𝕄 | E.Realize (Sum.elim a x)} ∧
        {d : Fin k → 𝕄 | {x : Fin n → 𝕄 | φ.Realize (Sum.elim x d)} =
          {x : Fin n → 𝕄 | E.Realize (Sum.elim a x)}}.Finite := by
  have : Nonempty (Fin n → 𝕄) := ⟨a⟩
  -- a formula that defines the class with the parameters `c`
  obtain ⟨χ, hχ, hχE⟩ := h.exists_formula_forall_imp hκ (x := a) (c := c) (d := a)
    (θ := E.relabel Sum.swap) fun σ hσ => by
      rw [Formula.realize_relabel, Sum.elim_swap]
      exact h₁ σ hσ
  replace hχE (y : Fin n → 𝕄) (hy : χ.Realize (Sum.elim y c)) : E.Realize (Sum.elim a y) := by
    have := hχE y hy
    rwa [Formula.realize_relabel, Sum.elim_swap] at this
  -- a formula that defines the finite set of the images of `c` with the parameters `a`
  set O : Set (Fin k → 𝕄) := {d | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ ∘ c = d}
    with hO
  have hinv {σ τ : 𝕄 ≃[L] 𝕄} (hσ : E.Realize (Sum.elim a (σ ∘ a)))
      (hτ : E.Realize (Sum.elim a (τ ∘ a))) : E.Realize (Sum.elim a (σ.comp τ ∘ a)) := by
    refine hE.trans hσ ?_
    have := (σ.sameType (Sum.elim a (τ ∘ a)) E).1 hτ
    rwa [Sum.comp_elim] at this
  have hinv' {σ : 𝕄 ≃[L] 𝕄} (hσ : E.Realize (Sum.elim a (σ ∘ a))) :
      E.Realize (Sum.elim a (σ.symm ∘ a)) := by
    have := (σ.symm.sameType (Sum.elim a (σ ∘ a)) E).1 hσ
    rw [Sum.comp_elim, show σ.symm ∘ σ ∘ a = a from funext fun i => σ.symm_apply_apply _] at this
    exact hE.symm this
  have hmem {σ : 𝕄 ≃[L] 𝕄} (hσ : E.Realize (Sum.elim a (σ ∘ a))) (d : Fin k → 𝕄) :
      σ ∘ d ∈ O ↔ d ∈ O := by
    constructor
    · rintro ⟨τ, hτ, e⟩
      refine ⟨σ.symm.comp τ, hinv (hinv' hσ) hτ, ?_⟩
      funext i
      rw [Function.comp_apply, Equiv.comp_apply, ← Function.comp_apply (f := τ), e]
      exact σ.symm_apply_apply _
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨σ.comp τ, hinv hσ hτ, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : L.Formula (Fin k ⊕ Fin n), ∀ d, θ.Realize (Sum.elim d a) ↔ d ∈ O := by
    have hdef : (Set.univ : Set 𝕄).Definable L O := by
      have h₃ (d : Fin k → 𝕄) : (Set.univ : Set 𝕄).Definable L {d} := by
        have := Set.definable_iInter_of_finite (A := (Set.univ : Set 𝕄)) (L := L)
          (f := fun i : Fin k => {x : Fin k → 𝕄 | x i = d i}) fun i =>
            (Set.Definable.singleton_of_mem L (Set.mem_univ (d i))).preimage_comp
              fun _ : Fin 1 => i
        convert this
        ext x
        simp [funext_iff]
      have := Set.definable_biUnion_finset (L := L) (f := fun d : Fin k → 𝕄 => {d}) h₃
        h₂.toFinset
      simpa using this
    have h₄ := h.definable_of_invariant hκ (A := Set.range a)
      ((Set.finite_range a).mk_lt_aleph0.trans_le hκ) hdef fun σ hσ d hd =>
        (hmem (by rw [show σ ∘ a = a from funext fun i => hσ _ ⟨i, rfl⟩]; exact hE.refl a) d).2 hd
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 h₄
    refine ⟨φ.relabel (Sum.elim (fun y => .inr y.2.choose) Sum.inl), fun d => ?_⟩
    rw [Formula.realize_relabel, hφ]
    refine iff_of_eq (congrArg φ.Realize (funext fun x => ?_))
    rcases x with x | x
    · exact x.2.choose_spec
    · rfl
  -- for the members of the class that have some property of `a`, the formula `θ` defines this set
  let θ' : L.Formula (Fin n ⊕ Fin n) :=
    ((θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))).iff
      (θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) :
        L.Formula ((Fin n ⊕ Fin n) ⊕ Fin k)).iAlls _
  have hθ' (x y : Fin n → 𝕄) : θ'.Realize (Sum.elim x y) ↔
      ∀ d, θ.Realize (Sum.elim d x) ↔ θ.Realize (Sum.elim d y) := by
    refine Formula.realize_iAlls.trans (forall_congr' fun d => ?_)
    refine BoundedFormula.realize_iff.trans (iff_congr ?_ ?_)
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg θ.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg θ.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
  obtain ⟨ψ, hψ, hψθ⟩ := h.exists_formula_forall_imp hκ (x := a) (c := (Fin.elim0 : Fin 0 → 𝕄))
    (d := a) (θ := ((E.relabel Sum.swap).imp θ' : L.Formula (Fin n ⊕ Fin n))) fun σ _ => by
      refine BoundedFormula.realize_imp.2 fun hσ => (hθ' _ _).2 fun d => ?_
      replace hσ : E.Realize (Sum.elim a (σ ∘ a)) := by
        have := Formula.realize_relabel.1 hσ
        rwa [Sum.elim_swap] at this
      have := (σ.symm.sameType (Sum.elim d (σ ∘ a)) θ)
      rw [Sum.comp_elim, show σ.symm ∘ σ ∘ a = a from funext fun i => σ.symm_apply_apply _] at this
      rw [this, hθ, hθ]
      exact hmem (hinv' hσ) d
  replace hψθ (x : Fin n → 𝕄) (hx : ψ.Realize (Sum.elim x Fin.elim0))
      (hax : E.Realize (Sum.elim a x)) (d : Fin k → 𝕄) :
      θ.Realize (Sum.elim d x) ↔ d ∈ O := by
    have := BoundedFormula.realize_imp.1 (hψθ x hx)
    exact ((hθ' _ _).1 (this (Formula.realize_relabel.2 (by rwa [Sum.elim_swap]))) d).trans (hθ d)
  -- the formula
  let φ : L.Formula ((Fin n ⊕ Fin k) ⊕ Fin n) :=
    (χ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ⊓
      E.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) ⊓
    (ψ.relabel (Sum.elim Sum.inr Fin.elim0) ⊓ θ.relabel (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))
  have hφ (x : Fin n → 𝕄) (d : Fin k → 𝕄) : (φ.iExs _).Realize (Sum.elim x d) ↔
      ∃ y : Fin n → 𝕄, (χ.Realize (Sum.elim y d) ∧ E.Realize (Sum.elim x y)) ∧
        ψ.Realize (Sum.elim y Fin.elim0) ∧ θ.Realize (Sum.elim d y) := by
    refine Formula.realize_iExs.trans (exists_congr fun y => ?_)
    refine Formula.realize_inf.trans (and_congr (Formula.realize_inf.trans (and_congr ?_ ?_))
      (Formula.realize_inf.trans (and_congr ?_ ?_)))
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg χ.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg E.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg ψ.Realize (funext fun x => ?_)))
      rcases x with x | x
      · rfl
      · exact x.elim0
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg θ.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
  have hc : c ∈ O := ⟨.refl L 𝕄, hE.refl a, rfl⟩
  refine ⟨φ.iExs _, Set.ext fun x => (hφ x c).trans ⟨?_, fun hx => ?_⟩, h₂.subset fun d hd => ?_⟩
  · rintro ⟨y, ⟨hy, hxy⟩, -⟩
    exact hE.trans (hχE y hy) (hE.symm hxy)
  · exact ⟨a, ⟨hχ, hE.symm hx⟩, hψ, (hθ c).2 hc⟩
  · obtain ⟨y, ⟨-, hay⟩, hy, hdy⟩ := (hφ a d).1 ((Set.ext_iff.1 hd a).2 (hE.refl a))
    exact (hψθ y hy hay d).1 hdy

/-- **From sets to tuples.** Let `C` be a small set of elements that have only finitely many images
under the automorphisms that map `a` to an equivalent tuple. If all tuples with the same type over
`C` as `a` are equivalent to `a`, then a finite tuple `c` from `C` has the properties that are used
in `FirstOrder.Language.IsMonster.exists_formula_of_finite_orbit`. -/
theorem exists_tuple_of_forall_sameTypeOver (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) {n : ℕ}
    {E : L.Formula (Fin n ⊕ Fin n)} {a : Fin n → 𝕄} {C : Set 𝕄} (hC : #C < κ)
    (hCfin : ∀ x ∈ C, {y | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ x = y}.Finite)
    (H : ∀ a', L.SameTypeOver C a a' → E.Realize (Sum.elim a a')) :
    ∃ (k : ℕ) (c : Fin k → 𝕄),
      (∀ σ : 𝕄 ≃[L] 𝕄, σ ∘ c = c → E.Realize (Sum.elim a (σ ∘ a))) ∧
      {d | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ ∘ c = d}.Finite := by
  classical
  obtain ⟨C₀, hC₀, h₀⟩ : ∃ C₀ : Finset 𝕄, (C₀ : Set 𝕄) ⊆ C ∧
      ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ C₀, σ c = c) → E.Realize (Sum.elim a (σ ∘ a)) := by
    by_contra! hno
    -- a tuple with the same type over `C` that is not equivalent
    let 𝓩 : Set (Set (Fin n → 𝕄)) := {Z | C.Definable L Z ∧ a ∈ Z}
    let F : Option 𝓩 → Set (Fin n → 𝕄) := fun o =>
      o.elim {x | E.Realize (Sum.elim a x)}ᶜ Subtype.val
    have hEdef : (Set.range a).Definable L {x | E.Realize (Sum.elim a x)} := by
      refine Set.definable_iff_exists_formula_sum.2
        ⟨E.relabel (Sum.map (fun i => ⟨a i, i, rfl⟩) id), Set.ext fun x => ?_⟩
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    obtain ⟨x, hx⟩ : (⋂ i, F i).Nonempty := by
      refine h.isSaturated.iInter_nonempty hκ (A := ↑(Set.range a ∪ C))
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ
          ((Set.finite_range a).mk_lt_aleph0.trans_le hκ) hC)) (lift_mk_lt_of_finite hκ) ?_
        fun s => ?_
      · rintro (_ | Z)
        · exact (hEdef.mono Set.subset_union_left).compl
        · exact Z.2.1.mono Set.subset_union_right
      · -- finitely many of the sets are definable over a finite subset of `C`
        have hZ (Z : 𝓩) := Set.definable_iff_finitely_definable.1 Z.2.1
        choose A hA hAZ using hZ
        obtain ⟨σ, hσ, hσa⟩ := hno (s.eraseNone.biUnion A) (by
          rw [Finset.coe_biUnion]
          exact Set.iUnion₂_subset fun Z _ => hA Z)
        refine ⟨σ ∘ a, Set.mem_iInter₂.2 ?_⟩
        rintro (_ | Z) hi
        · exact hσa
        · refine ((hAZ Z).equiv_comp_mem_iff σ (fun c hc => hσ c ?_) a).2 Z.2.2
          exact Finset.mem_biUnion.2 ⟨Z, Finset.mem_eraseNone.2 hi, hc⟩
    rw [Set.mem_iInter] at hx
    refine hx none (H x (sameTypeOver_iff_forall_definable.2 fun Z hZ => ?_))
    by_cases haZ : a ∈ Z
    · exact iff_of_true haZ (hx (some ⟨Z, hZ, haZ⟩))
    · exact iff_of_false haZ (hx (some ⟨Zᶜ, hZ.compl, haZ⟩))
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin C₀
  refine ⟨k, fun i => e.symm i, fun σ hσ => h₀ σ fun c hc => ?_, ?_⟩
  · have := congrFun hσ (e ⟨c, hc⟩)
    simpa using this
  · refine (Set.Finite.pi' fun i : Fin k => hCfin _ (hC₀ (e.symm i).2)).subset ?_
    rintro d ⟨σ, hσ, rfl⟩ i
    exact ⟨σ, hσ, rfl⟩

/-- **Neumann's lemma for an imaginary element.** Let `x` be a small family of elements each of
which has infinitely many images under the automorphisms that map the tuple `a` to an equivalent
tuple. Then one of these automorphisms moves all members of the family out of a given small set. -/
theorem exists_equiv_forall_notMem (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) {n : ℕ}
    {E : L.Formula (Fin n ⊕ Fin n)}
    (hE : Equivalence fun a b : Fin n → 𝕄 => E.Realize (Sum.elim a b)) {a : Fin n → 𝕄}
    {J : Type} {x : J → 𝕄} (hJ : lift.{w} #J < lift.{0} κ)
    (hx : ∀ j, {y | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ (x j) = y}.Infinite)
    {D : Set 𝕄} (hD : #D < κ) :
    ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ ∀ j, σ (x j) ∉ D := by
  classical
  -- the group of the automorphisms that preserve the class
  let G : Subgroup (_root_.Equiv.Perm 𝕄) :=
    { carrier := {g | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ ⇑σ = g}
      one_mem' := ⟨Equiv.refl L 𝕄, hE.refl a, rfl⟩
      mul_mem' := by
        rintro g g' ⟨σ, hσ, hg⟩ ⟨τ, hτ, hg'⟩
        refine ⟨σ.comp τ, hE.trans hσ ?_, by rw [_root_.Equiv.Perm.coe_mul, ← hg, ← hg']; rfl⟩
        have := (σ.sameType (Sum.elim a (τ ∘ a)) E).1 hτ
        rwa [Sum.comp_elim] at this
      inv_mem' := by
        rintro g ⟨σ, hσ, h⟩
        refine ⟨σ.symm, hE.symm ?_, funext fun x => ?_⟩
        · have := (σ.symm.sameType (Sum.elim a (σ ∘ a)) E).1 hσ
          rwa [Sum.comp_elim, show σ.symm ∘ σ ∘ a = a from
            funext fun i => σ.symm_apply_apply _] at this
        · rw [_root_.Equiv.Perm.eq_inv_iff_eq, ← h]
          exact σ.apply_symm_apply x }
  -- realize the type of `a` and `x` by tuples with the required properties
  let 𝓩 : Set (Set (Fin n ⊕ J → 𝕄)) := {Z | (∅ : Set 𝕄).Definable L Z ∧ Sum.elim a x ∈ Z}
  let F : Option (𝓩 ⊕ J × D) → Set (Fin n ⊕ J → 𝕄) := fun o =>
    o.elim {v | E.Realize (Sum.elim a (v ∘ Sum.inl))}
      (Sum.elim Subtype.val fun p => {v | v (.inr p.1) = p.2}ᶜ)
  have hEdef : (Set.range a).Definable L {y | E.Realize (Sum.elim a y)} := by
    refine Set.definable_iff_exists_formula_sum.2
      ⟨E.relabel (Sum.map (fun i => ⟨a i, i, rfl⟩) id), Set.ext fun y => ?_⟩
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  obtain ⟨v, hv⟩ : (⋂ i, F i).Nonempty := by
    refine h.isSaturated.iInter_nonempty hκ (A := ↑(Set.range a ∪ D))
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ
        ((Set.finite_range a).mk_lt_aleph0.trans_le hκ) hD))
      (lift_mk_sum_lt hκ (lift_mk_lt_of_finite hκ) hJ) ?_ fun s => ?_
    · rintro (_ | Z | p)
      · exact (hEdef.preimage_comp Sum.inl).mono Set.subset_union_left
      · exact Z.2.1.mono (Set.empty_subset _)
      · exact ((Set.Definable.singleton_of_mem L (Set.mem_union_right _ p.2.2)).preimage_comp
          fun _ : Fin 1 => (.inr p.1 : Fin n ⊕ J)).compl
    · -- the lemma for finite sets, applied to the elements that occur in `s`
      obtain ⟨⟨g, σ, hσ, hg⟩, hdisj⟩ :=
        PaperLib.MulAction.exists_disjoint_smul_of_infinite_orbit_on (G := G)
          (Γ := (fun p : J × D => x p.1) '' s.eraseNone.toRight)
          (Δ := (fun p : J × D => (p.2 : 𝕄)) '' s.eraseNone.toRight) (by
            rintro _ ⟨p, -, rfl⟩
            refine (hx p.1).mono ?_
            rintro _ ⟨σ, hσ, rfl⟩
            exact ⟨⟨σ.toEquiv, σ, hσ, rfl⟩, rfl⟩)
          (s.eraseNone.toRight.finite_toSet.image _) (s.eraseNone.toRight.finite_toSet.image _)
      refine ⟨σ ∘ Sum.elim a x, Set.mem_iInter₂.2 ?_⟩
      rintro (_ | Z | p) hi
      · exact hσ
      · exact (Z.2.1.equiv_comp_mem_iff σ (by simp) _).2 Z.2.2
      · intro hp
        have hps := Finset.mem_coe.2 (Finset.mem_toRight.2 (Finset.mem_eraseNone.2 hi))
        exact Set.disjoint_left.1 hdisj ⟨_, ⟨p, hps, rfl⟩, (congrFun hg (x p.1)).symm⟩
          ⟨p, hps, hp.symm⟩
  rw [Set.mem_iInter] at hv
  have hav : L.SameType (Sum.elim a x) v := .of_forall_imp fun φ hφ =>
    hv (some (.inl ⟨{w | φ.Realize w}, Set.empty_definable_iff.2 ⟨φ, rfl⟩, hφ⟩))
  obtain ⟨σ, hσ⟩ := h.exists_equiv_of_sameType (lift_mk_sum_lt hκ (lift_mk_lt_of_finite hκ) hJ) hav
  refine ⟨σ, ?_, fun j hj => hv (some (.inr (j, ⟨_, hj⟩))) (hσ (.inr j)).symm⟩
  have := hv none
  rwa [show σ ∘ a = v ∘ Sum.inl from funext fun i => hσ (.inl i)]

end IsMonster

/-- A formula with parameters in an elementary substructure that has a solution in the larger
structure also has one in the substructure. -/
private theorem exists_realize_iff {M : Type*} {N : Type*} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) {α β : Type*} [Finite α] (φ : L.Formula (β ⊕ α)) (b : β → M) :
    (∃ x : α → N, φ.Realize (Sum.elim (f ∘ b) x)) ↔ ∃ x : α → M, φ.Realize (Sum.elim b x) := by
  rw [← Formula.realize_iExs, ← Formula.realize_iExs, f.map_formula]

/-- If a formula defines an equivalence relation in a structure, then it does so in every
elementarily equivalent structure. -/
theorem ElementarilyEquivalent.equivalence_realize {M : Type*} {N : Type*} [L.Structure M]
    [L.Structure N] (h : M ≅[L] N) {n : ℕ} {E : L.Formula (Fin n ⊕ Fin n)}
    (hE : Equivalence fun a b : Fin n → M => E.Realize (Sum.elim a b)) :
    Equivalence fun a b : Fin n → N => E.Realize (Sum.elim a b) := by
  have key {α : Type} [Finite α] (φ : L.Formula α) (hφ : ∀ x : α → M, φ.Realize x)
      (x : α → N) : φ.Realize x := by
    have h₁ : M ⊨ ((φ.relabel Sum.inr : L.Formula (Empty ⊕ α)).iAlls α : L.Sentence) := by
      refine Formula.realize_iAlls.2 fun x => ?_
      have := Formula.realize_relabel (φ := φ) (g := (Sum.inr : α → Empty ⊕ α))
        (v := Sum.elim default x)
      rw [Sum.elim_comp_inr] at this
      exact this.2 (hφ x)
    have h₂ := Formula.realize_iAlls.1 ((elementarilyEquivalent_iff.1 h _).1 h₁) x
    have := Formula.realize_relabel (φ := φ) (g := (Sum.inr : α → Empty ⊕ α))
      (v := Sum.elim default x)
    rw [Sum.elim_comp_inr] at this
    exact this.1 h₂
  refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
  · have := key (E.relabel (Sum.elim id id)) (fun x => by
      rw [Formula.realize_relabel, Sum.comp_elim]; exact hE.refl x) x
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  · have := key (E.imp (E.relabel Sum.swap) : L.Formula (Fin n ⊕ Fin n)) (fun v => by
      refine BoundedFormula.realize_imp.2 fun hv => Formula.realize_relabel.2 ?_
      rw [← Sum.elim_comp_inl_inr v, Sum.elim_swap]
      exact hE.symm (by rwa [Sum.elim_comp_inl_inr])) (Sum.elim x y)
    have := Formula.realize_relabel.1 (BoundedFormula.realize_imp.1 this hxy)
    rwa [Sum.elim_swap] at this
  · have := key ((E.relabel Sum.inl).imp ((E.relabel (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).imp
        (E.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr))) :
          L.Formula ((Fin n ⊕ Fin n) ⊕ Fin n)) (fun v => by
      refine BoundedFormula.realize_imp.2 fun h₁ => BoundedFormula.realize_imp.2 fun h₂ =>
        Formula.realize_relabel.2 ?_
      replace h₁ := Formula.realize_relabel.1 h₁
      replace h₂ := Formula.realize_relabel.1 h₂
      rw [Sum.comp_elim] at h₂ ⊢
      rw [← Sum.elim_comp_inl_inr (v ∘ Sum.inl)] at h₁
      exact hE.trans h₁ h₂) (Sum.elim (Sum.elim x y) z)
    have h₁ := BoundedFormula.realize_imp.1 (BoundedFormula.realize_imp.1 this
      (Formula.realize_relabel.2 (by rwa [Sum.elim_comp_inl])))
      (Formula.realize_relabel.2 (by
        rwa [Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr,
          Sum.elim_comp_inr]))
    have := Formula.realize_relabel.1 h₁
    rwa [Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inl,
      Sum.elim_comp_inr] at this

/-- **Weak elimination of imaginaries from monster models.** It is enough to find for every tuple
`a` in a monster model and for every definable equivalence relation a finite tuple `c` as in
`FirstOrder.Language.IsMonster.exists_formula_of_finite_orbit`. -/
theorem Theory.hasWeakEliminationOfImaginaries_of_isMonster {T : L.Theory}
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (h : ∀ (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
      ∀ (n : ℕ) (E : L.Formula (Fin n ⊕ Fin n)),
        (Equivalence fun a b : Fin n → 𝕄 => E.Realize (Sum.elim a b)) → ∀ a : Fin n → 𝕄,
          ∃ (k : ℕ) (c : Fin k → 𝕄),
            (∀ σ : 𝕄 ≃[L] 𝕄, σ ∘ c = c → E.Realize (Sum.elim a (σ ∘ a))) ∧
            {d | ∃ σ : 𝕄 ≃[L] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ ∘ c = d}.Finite) :
    T.HasWeakEliminationOfImaginaries := by
  intro M _ _ _ n E hE a
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{u, v, max u v, max u v} (L := L) M κ
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have hE' := f.elementarilyEquivalent.equivalence_realize hE
  obtain ⟨k, c, h₁, h₂⟩ := h 𝕄 h𝕄 n E hE' (f ∘ a)
  obtain ⟨φ, hφ, hfin⟩ := h𝕄.exists_formula_of_finite_orbit hκ hE' h₁ h₂
  -- that the class is defined by `φ(x; d)` is a property of `d` that is given by a formula
  let θ : L.Formula (Fin n ⊕ Fin k) :=
    ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).iff
      (E.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) :
        L.Formula ((Fin n ⊕ Fin k) ⊕ Fin n)).iAlls _
  have hθ {N : Type (max u v)} [L.Structure N] (b : Fin n → N) (d : Fin k → N) :
      θ.Realize (Sum.elim b d) ↔ {x : Fin n → N | φ.Realize (Sum.elim x d)} =
        {x : Fin n → N | E.Realize (Sum.elim b x)} := by
    rw [Set.ext_iff]
    refine Formula.realize_iAlls.trans (forall_congr' fun x => ?_)
    refine BoundedFormula.realize_iff.trans (iff_congr ?_ ?_)
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
    · refine Formula.realize_relabel.trans (iff_of_eq (congrArg E.Realize (funext fun x => ?_)))
      rcases x with x | x <;> rfl
  refine ⟨k, φ, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := (exists_realize_iff f θ a).1 ⟨c, (hθ _ _).2 hφ⟩
    exact ⟨d, (hθ _ _).1 hd⟩
  · refine (hfin.preimage (f := fun d : Fin k → M => f ∘ d)
      fun d _ d' _ e => funext fun i => f.injective (congrFun e i)).subset fun d hd => ?_
    refine (hθ _ _).1 ?_
    rw [← Sum.comp_elim, f.map_formula]
    exact (hθ _ _).2 hd

end FirstOrder.Language
