module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Order
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Common.Monster
import Formalized.Common.Monster.Saturated
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.ModelTheory.ModelExistence.OmittingTypes

/-!
# Elementary end extensions of countable ordered structures

Let `L` be a countable language with an order. An extension `B` of a linearly ordered structure `A`
is an *end extension* if `A` is an initial segment of `B`.

* `FirstOrder.Language.collection_of_endExtension`: a structure with a proper elementary end
  extension satisfies the collection scheme (`FirstOrder.Language.Collection`).
* `FirstOrder.Language.Collection.exists_endExtension`: a theorem of H. J. Keisler, *Some model
  theoretic results for ω-logic*, Israel J. Math. 4 (1966), 249–261. If `A` is countable and
  nonempty, has no greatest element and satisfies the collection scheme, then `A` has a countable
  proper elementary end extension. We add a constant `w` that is larger than all elements of `A`,
  and we omit, for every `a` in `A`, the type of an element `x < a` that is different from all
  elements of `A` below `a`. Suppose that a formula `φ(x,w)` isolates this type. Then for every
  `z < a` in `A` the formula `φ(z,w)` is false for all large `w`. By the collection scheme there is
  one bound for all `z < a`. So `∃ x, φ(x,w)` is false for all large `w`, a contradiction.
* `FirstOrder.Language.Collection.exists_omegaOne_like`: such a structure `A` has an elementary end
  extension with `ℵ₁` elements in which there are only countably many elements below every element.
  We take an `ℵ₁`-saturated elementary extension `M` of `A` and consider the elementary
  substructures of `M` that are end extensions of `A` and have only countably many elements below
  every element. Zorn's lemma gives one that has no proper end extension of this kind. By Keisler's
  theorem it is uncountable.

The proof of Keisler's theorem uses a form of the omitting types theorem without constants
(`FirstOrder.Language.EndExtension.exists_countable_omitting`).
-/

@[expose] public section

open Cardinal

namespace FirstOrder.Language

/-- The **collection scheme** for all formulas of the language `L`: if `a` is an element, and if for
every `x < a` there is a `y` with `φ(x,y)`, then there is a common bound for such elements `y`. The
formula may have parameters. -/
def Collection (L : Language.{0, 0}) (A : Type) [L.Structure A] [LT A] : Prop :=
  ∀ {α : Type} (φ : L.Formula (α ⊕ Fin 2)) (v : α → A) (a : A),
    (∀ x < a, ∃ y, φ.Realize (Sum.elim v ![x, y])) →
      ∃ b, ∀ x < a, ∃ y < b, φ.Realize (Sum.elim v ![x, y])

variable {L : Language.{0, 0}}

namespace EndExtension

/-! ### Formulas -/

section Formulas

variable {α M : Type} [L.Structure M]

/-- The formula `∃ x, φ(v,x)`. -/
noncomputable def ex (φ : L.Formula (α ⊕ Unit)) : L.Formula α := φ.iExs Unit

/-- The formula `∀ x, φ(v,x)`. -/
noncomputable def all (φ : L.Formula (α ⊕ Unit)) : L.Formula α := φ.iAlls Unit

@[simp]
theorem realize_ex {φ : L.Formula (α ⊕ Unit)} {v : α → M} :
    (ex φ).Realize v ↔ ∃ x, φ.Realize (Sum.elim v fun _ => x) :=
  Formula.realize_iExs.trans ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

@[simp]
theorem realize_all {φ : L.Formula (α ⊕ Unit)} {v : α → M} :
    (all φ).Realize v ↔ ∀ x, φ.Realize (Sum.elim v fun _ => x) :=
  Formula.realize_iAlls.trans ⟨fun hx x => hx fun _ => x, fun hx x => hx (x ())⟩

variable [L.IsOrdered]

/-- The formula `x < y` for two variables `x` and `y`. -/
def lt (x y : α) : L.Formula α := (Term.var (Sum.inl x)).lt (Term.var (Sum.inl y))

variable [Preorder M] [L.OrderedStructure M]

@[simp]
theorem realize_lt {x y : α} {v : α → M} : (lt x y : L.Formula α).Realize v ↔ v x < v y :=
  Term.realize_lt

/-- The formula `∀ x < a, ∃ y, φ(v,x,y)` in the variables `v` and `a`. -/
noncomputable def total (φ : L.Formula (α ⊕ Fin 2)) : L.Formula (α ⊕ Unit) :=
  all <| (lt (.inr ()) (.inl (.inr ()))).imp <| ex <|
    φ.relabel (Sum.elim (fun i => .inl (.inl (.inl i))) ![.inl (.inr ()), .inr ()])

theorem realize_total {φ : L.Formula (α ⊕ Fin 2)} {v : α → M} {a : M} :
    (total φ).Realize (Sum.elim v fun _ => a) ↔
      ∀ x < a, ∃ y, φ.Realize (Sum.elim v ![x, y]) := by
  simp only [total, realize_ex, realize_all, Formula.realize_imp, realize_lt,
    Formula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y =>
    iff_of_eq (congrArg φ.Realize (funext ?_))
  rintro (i | i)
  · rfl
  · revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The formula `∃ b, ∀ x < a, ∃ y < b, φ(v,x,y)` in the variables `v` and `a`. -/
noncomputable def bounded (φ : L.Formula (α ⊕ Fin 2)) : L.Formula (α ⊕ Unit) :=
  ex <| all <| (lt (.inr ()) (.inl (.inl (.inr ())))).imp <|
    ex <| lt (.inr ()) (.inl (.inl (.inr ()))) ⊓
      φ.relabel (Sum.elim (fun i => .inl (.inl (.inl (.inl i)))) ![.inl (.inr ()), .inr ()])

theorem realize_bounded {φ : L.Formula (α ⊕ Fin 2)} {v : α → M} {a : M} :
    (bounded φ).Realize (Sum.elim v fun _ => a) ↔
      ∃ b, ∀ x < a, ∃ y < b, φ.Realize (Sum.elim v ![x, y]) := by
  simp only [bounded, realize_ex, realize_all, Formula.realize_imp, realize_lt, Formula.realize_inf,
    Formula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
  refine exists_congr fun b => forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun _ => iff_of_eq (congrArg φ.Realize (funext ?_))
  rintro (i | i)
  · rfl
  · revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

end Formulas

/-- If a formula is true for all families of elements of `A`, then it is true for all families of
elements of every structure that is elementarily equivalent to `A`. -/
theorem forall_realize_of_elementarilyEquivalent {A B α : Type} [L.Structure A] [L.Structure B]
    [Nonempty A] (hAB : A ≅[L] B) {φ : L.Formula α} (h : ∀ v : α → A, φ.Realize v) (v : α → B) :
    φ.Realize v := by
  classical
  have : Nonempty B := hAB.nonempty_iff.1 inferInstance
  by_contra hv
  have key (M : Type) [L.Structure M] [Nonempty M] :
      (∃ v : α → M, ¬ φ.Realize v) ↔ φ.not.exClosure.Realize M := by
    rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
    refine exists_congr fun v => ?_
    let := constantsOn.structure v
    exact Formula.realize_not.symm.trans (Formula.realize_equivSentence M φ.not).symm
  obtain ⟨w, hw⟩ := (key A).2 <| (hAB.realize_sentence _).2 <| (key B).1 ⟨v, hv⟩
  exact hw (h w)

/-! ### Omitting types -/

/-- A formula with constants from `C` as a formula with variables instead of these constants. -/
theorem exists_formula_realize_iff {C : Type} (φ : L[[C]].BoundedFormula Empty 1) :
    ∃ ψ : L.Formula (C ⊕ Unit), ∀ (M : Type) [L.Structure M] [L[[C]].Structure M]
      [(L.lhomWithConstants C).IsExpansionOn M] (x : M),
      ψ.Realize (Sum.elim (fun c => (L.con c : M)) fun _ => x) ↔
        φ.Realize Empty.elim fun _ => x := by
  refine ⟨(BoundedFormula.constantsVarsEquiv φ).toFormula.relabel
    (Sum.elim (Sum.elim Sum.inl Empty.elim) fun _ => Sum.inr ()), fun M _ _ _ x => ?_⟩
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula,
    ← BoundedFormula.realize_constantsVarsEquiv]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize _) (funext ?_) rfl)
  rintro (i | i)
  · rfl
  · exact i.elim

/-- A formula with variables from `C` as a formula with constants instead of these variables. -/
theorem exists_boundedFormula_realize_iff {C : Type} (ψ : L.Formula (C ⊕ Unit)) :
    ∃ φ : L[[C]].BoundedFormula Empty 1, ∀ (M : Type) [L.Structure M] [L[[C]].Structure M]
      [(L.lhomWithConstants C).IsExpansionOn M] (x : M),
      ψ.Realize (Sum.elim (fun c => (L.con c : M)) fun _ => x) ↔
        φ.Realize Empty.elim fun _ => x := by
  refine ⟨BoundedFormula.constantsVarsEquiv.symm (BoundedFormula.relabel (n := 1) (k := 0)
    (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => Sum.inr 0) ψ), fun M _ _ _ x => ?_⟩
  rw [← BoundedFormula.realize_constantsVarsEquiv, _root_.Equiv.apply_symm_apply]
  refine Iff.trans ?_ BoundedFormula.realize_relabel.symm
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize _) (funext ?_) (Subsingleton.elim _ _))
  rintro (i | i) <;> rfl

/-- **Omitting types** in a countable language. Let `v i` be families of elements of `A`, for `i`
in a set `I` with a proper filter `F`. Let `P k` be countably many sets of formulas in one variable
`x` with parameters from the family. Suppose that no formula `φ` isolates one of them: if every
formula `ψ` in `P k` follows from `φ` for almost all `i`, then for almost all `i` no element
satisfies `φ`. Then there is a countable structure `B` with a family `u` of elements that satisfies
all formulas that `v i` satisfies for almost all `i`, and in which none of the sets `P k` is
realized. -/
theorem exists_countable_omitting [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {A C I κ : Type} [L.Structure A] [Nonempty A] [Countable C]
    [Countable κ] (F : Filter I) [F.NeBot] (v : I → C → A) (P : κ → Set (L.Formula (C ⊕ Unit)))
    (hP : ∀ k (φ : L.Formula (C ⊕ Unit)),
      (∀ ψ ∈ P k, ∀ᶠ i in F, ∀ x,
        φ.Realize (Sum.elim (v i) fun _ => x) → ψ.Realize (Sum.elim (v i) fun _ => x)) →
      ∀ᶠ i in F, ∀ x, ¬ φ.Realize (Sum.elim (v i) fun _ => x)) :
    ∃ (B : Type) (_ : L.Structure B) (u : C → B), Countable B ∧
      (∀ φ : L.Formula C, (∀ᶠ i in F, φ.Realize (v i)) → φ.Realize u) ∧
      ∀ k x, ∃ ψ ∈ P k, ¬ ψ.Realize (Sum.elim u fun _ => x) := by
  classical
  have : Countable L.Symbols := inferInstanceAs (Countable (_ ⊕ _))
  -- the sentences that are true for almost all `i`
  let T : L[[C]].Theory := {σ | ∀ᶠ i in F, (Formula.equivSentence.symm σ).Realize (v i)}
  have hfin (s : Finset L[[C]].Sentence) (hs : ↑s ⊆ T) : ∀ᶠ i in F,
      letI := constantsOn.structure (v i)
      A ⊨ (s : L[[C]].Theory) := by
    filter_upwards [(Filter.eventually_all_finset s).2 fun σ hσ => hs hσ] with i hi
    let := constantsOn.structure (v i)
    exact Theory.model_iff _ |>.2 fun σ hσ =>
      (Formula.realize_equivSentence_symm A σ (v i)).1 (hi σ hσ)
  -- the set `T` contains all sentences that follow from it, and it is satisfiable
  have hmem (σ : L[[C]].Sentence) (h : T ⊨ᵇ σ) : σ ∈ T := by
    obtain ⟨s, hs, hsσ⟩ := Theory.models_iff_finset_models.1 h
    filter_upwards [hfin s hs] with i hi
    let := constantsOn.structure (v i)
    exact (Formula.realize_equivSentence_symm A σ (v i)).2 (hsσ.realize_sentence A)
  have hT : T.IsSatisfiable := Theory.isSatisfiable_iff_isFinitelySatisfiable.2 fun s hs => by
    obtain ⟨i, hi⟩ := (hfin s hs).exists
    let := constantsOn.structure (v i)
    exact Theory.Model.isSatisfiable A
  choose f hf using exists_boundedFormula_realize_iff (L := L) (C := C)
  obtain ⟨B, _, hB, -, hBT, hBP⟩ := Theory.exists_countable_model_omitting.{0, 0, 0} hT
    (fun k => f '' P k) fun k hk => by
      obtain ⟨φ, hφ, hφP⟩ := Theory.isolatesFO_iff.1 hk
      obtain ⟨φ', hφ'⟩ := exists_formula_realize_iff φ
      have h := hP k φ' fun ψ hψ => by
        filter_upwards [hmem _ (hφP _ ⟨ψ, hψ, rfl⟩)] with i hi x
        let := constantsOn.structure (v i)
        rw [Formula.realize_equivSentence_symm, Sentence.realize_alls] at hi
        exact fun hx => (hf ψ A x).2 (BoundedFormula.realize_imp.1 (hi _) ((hφ' A x).1 hx))
      obtain ⟨M⟩ := hφ
      obtain ⟨hM, hMT⟩ := Theory.model_insert_iff.1 M.is_model
      have h' : φ.exs.not ∈ T := by
        filter_upwards [h] with i hi
        let := constantsOn.structure (v i)
        rw [Formula.realize_equivSentence_symm, Sentence.realize_not, Sentence.realize_exs]
        rintro ⟨x, hx⟩
        refine hi (x 0) ((hφ' A (x 0)).2 ?_)
        convert hx using 1
        exact funext fun j => congrArg x (Subsingleton.elim _ _)
      exact (Sentence.realize_not M).1 (T.realize_sentence_of_mem h') hM
  -- the family `u` consists of the values of the constants
  let _ : L.Structure B := (L.lhomWithConstants C).reduct B
  have : (L.lhomWithConstants C).IsExpansionOn B := LHom.isExpansionOn_reduct _ _
  refine ⟨B, inferInstance, fun c => (L.con c : B), hB, fun φ hφ => ?_, fun k x => ?_⟩
  · refine (Formula.realize_equivSentence B φ).1 (T.realize_sentence_of_mem ?_)
    simpa only [T, Set.mem_ofPred_eq, _root_.Equiv.symm_apply_apply] using hφ
  · obtain ⟨_, ⟨ψ, hψ, rfl⟩, hx⟩ := omitsFOType_iff.1 (hBP k) fun _ => x
    exact ⟨ψ, hψ, fun h => hx ((hf ψ B x).1 h)⟩

/-! ### Elementary substructures

By the test of Tarski and Vaught a subset `N` of a structure is an elementary substructure if it
meets every nonempty set that is definable with parameters from `N`
(`FirstOrder.Language.MeetsDefinable`). -/

/-- The elementary substructure that belongs to such a subset `N` has the elements of `N`. -/
theorem mem_toElementarySubstructure {M : Type} [L.Structure M] {N : Set M}
    (hN : L.MeetsDefinable N) {x : M} : x ∈ hN.toElementarySubstructure ↔ x ∈ N := by
  rw [← SetLike.mem_coe]
  exact iff_of_eq (congrArg (x ∈ ·) hN.closure_eq_self)

/-- The range of an elementary embedding is an elementary substructure. -/
theorem meetsDefinable_range {B M : Type} [L.Structure B] [L.Structure M] (j : B ↪ₑ[L] M) :
    L.MeetsDefinable (Set.range j) := by
  let e : B ≃[L] j.toEmbedding.toHom.range := j.toEmbedding.equivRange
  refine ElementarySubstructure.meetsDefinable ⟨j.toEmbedding.toHom.range, fun n φ x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : Fin n → B, x = e ∘ y :=
    ⟨e.symm ∘ x, funext fun i => (e.apply_symm_apply (x i)).symm⟩
  exact (j.map_formula φ y).trans (StrongHomClass.realize_formula e φ).symm

/-- The union of a chain of elementary substructures is an elementary substructure. -/
theorem meetsDefinable_sUnion {M : Type} [L.Structure M] {c : Set (Set M)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (h : ∀ N ∈ c, L.MeetsDefinable N) :
    L.MeetsDefinable (⋃₀ c) := by
  intro D hD hDc
  obtain ⟨s, hs, hDs⟩ := Set.definable_iff_finitely_definable.1 hDc
  obtain ⟨N, hN, hsN⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
    hc.directedOn s.finite_toSet hs
  obtain ⟨x, hxD, hxN⟩ := h N hN D hD (hDs.mono hsN)
  exact ⟨x, hxD, N, hN, hxN⟩

/-! ### Two remarks on linear orders -/

/-- For subsets of an ordered set: `N` is an initial segment of the larger set `N'`. -/
def EndExt {M : Type} [LE M] (N N' : Set M) : Prop :=
  N ⊆ N' ∧ ∀ x ∈ N, ∀ y ∈ N', y ≤ x → y ∈ N

theorem EndExt.trans {M : Type} [LE M] {N N' N'' : Set M} (h : EndExt N N') (h' : EndExt N' N'') :
    EndExt N N'' :=
  ⟨h.1.trans h'.1, fun x hx y hy hyx => h.2 x hx y (h'.2 x (h.1 hx) y hy hyx) hyx⟩

/-- An uncountable linear order in which there are only countably many elements below every element
has exactly `ℵ₁` elements. -/
theorem mk_eq_aleph_one {M : Type} [LinearOrder M] [Uncountable M]
    (h : ∀ a : M, (Set.Iio a).Countable) : #M = ℵ₁ := by
  have h₁ : ℵ₁ ≤ #M := aleph_one_le_iff.2 aleph0_lt_mk
  refine le_antisymm ?_ h₁
  -- a subset with `ℵ₁` elements is unbounded
  obtain ⟨s, hs⟩ := le_mk_iff_exists_set.1 h₁
  have hunb (x : M) : ∃ y : s, x ≤ y := by
    by_contra! hx
    have : s.Countable := (h x).mono fun y hy => hx ⟨y, hy⟩
    exact (this.le_aleph0.trans_lt aleph0_lt_aleph_one).ne hs
  have huniv : (⋃ y : s, Set.Iic (y : M)) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hunb x)
  rw [← mk_univ, ← huniv]
  calc #(⋃ y : s, Set.Iic (y : M)) ≤ #s * ⨆ y : s, #(Set.Iic (y : M)) := mk_iUnion_le _
    _ ≤ ℵ₁ * ℵ₀ := mul_le_mul' hs.le <| ciSup_le' fun y => by
      rw [← Set.insert_Iio]
      exact ((h y).insert _).le_aleph0
    _ = ℵ₁ := mul_aleph0_eq (aleph0_le_aleph 1)

end EndExtension

open EndExtension

variable [L.IsOrdered]

/-! ### The collection scheme and end extensions -/

/-- A structure with a proper elementary end extension satisfies the collection scheme. -/
theorem collection_of_endExtension {A B : Type} [L.Structure A] [LinearOrder A]
    [L.OrderedStructure A] [L.Structure B] [LinearOrder B] [L.OrderedStructure B] (f : A ↪ₑ[L] B)
    (hf : ∀ (a : A) (b : B), b ≤ f a → b ∈ Set.range f) (hne : ¬ Function.Surjective f) :
    L.Collection A := by
  intro α φ v a h
  obtain ⟨b, hb⟩ : ∃ b, b ∉ Set.range f := by
    simpa [Function.Surjective] using hne
  have hfb (y : A) : f y < b := not_le.1 fun h => hb (hf y b h)
  rw [← realize_bounded, ← f.map_formula, Sum.comp_elim]
  refine realize_bounded.2 ⟨b, fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := hf a x hx.le
  obtain ⟨y, hy⟩ := h x ((HomClass.strictMono f).lt_iff_lt.1 hx)
  refine ⟨f y, hfb y, ?_⟩
  rw [← f.map_formula, Sum.comp_elim] at hy
  convert hy using 2
  exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The collection scheme depends only on the complete theory of the structure. -/
theorem Collection.of_elementarilyEquivalent {A B : Type} [L.Structure A] [LinearOrder A]
    [L.OrderedStructure A] [L.Structure B] [LinearOrder B] [L.OrderedStructure B] [Nonempty A]
    (h : L.Collection A) (hAB : A ≅[L] B) : L.Collection B := by
  intro α φ v a hv
  have := forall_realize_of_elementarilyEquivalent hAB (φ := (total φ).imp (bounded φ))
    (fun w => by
      have := h φ (w ∘ Sum.inl) (w (.inr ()))
      rw [← realize_total, ← realize_bounded] at this
      convert Formula.realize_imp.2 this using 1
      exact (Sum.elim_comp_inl_inr w).symm) (Sum.elim v fun _ => a)
  rw [Formula.realize_imp, realize_total, realize_bounded] at this
  exact this hv

open Filter in
/-- **Keisler's theorem.** Every nonempty countable linearly ordered structure without a greatest
element that satisfies the collection scheme has a countable proper elementary end extension. -/
theorem Collection.exists_endExtension [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {A : Type} [L.Structure A] [LinearOrder A]
    [L.OrderedStructure A] [Countable A] [Nonempty A] [NoMaxOrder A] (h : L.Collection A) :
    ∃ (B : Type) (_ : L.Structure B) (_ : LinearOrder B) (_ : L.OrderedStructure B)
      (f : A ↪ₑ[L] B), Countable B ∧ (∀ (a : A) (b : B), b ≤ f a → b ∈ Set.range f) ∧
        ¬ Function.Surjective f := by
  classical
  -- the formulas `x < a` and `x ≠ z` for `z < a`
  let P (a : A) : Set (L.Formula ((A ⊕ Unit) ⊕ Unit)) := insert (lt (.inr ()) (.inl (.inl a)))
    {ψ | ∃ z < a, ψ = ((Term.var (.inr ())).equal (.var (.inl (.inl z)))).not}
  obtain ⟨B, _, u, hB, hu, huP⟩ := exists_countable_omitting (atTop : Filter A)
    (fun w => Sum.elim id fun _ => w) P fun a φ hφ => by
      -- the relation `∀ w > y, ¬ φ(z,w)` between `z` and `y`
      let θ : L.Formula (A ⊕ Fin 2) := all <| (lt (.inl (.inr 1)) (.inr ())).imp <|
        φ.not.relabel (Sum.elim (Sum.elim (fun a => .inl (.inl a)) fun _ => .inr ())
          fun _ => .inl (.inr 0))
      have hθ (z y : A) : θ.Realize (Sum.elim id ![z, y]) ↔
          ∀ w, y < w → ¬ φ.Realize (Sum.elim (Sum.elim id fun _ => w) fun _ => z) := by
        simp only [θ, realize_all, Formula.realize_imp, realize_lt, Formula.realize_relabel,
          Formula.realize_not]
        refine forall_congr' fun w => imp_congr Iff.rfl <| not_congr <|
          iff_of_eq <| congrArg φ.Realize <| funext ?_
        rintro ((i | i) | i) <;> rfl
      obtain ⟨b, hb⟩ := h θ id a fun z hz => by
        obtain ⟨y, hy⟩ := eventually_atTop.1 (hφ _ (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩))
        exact ⟨y, (hθ z y).2 fun w hw hw' => by simpa using hy w hw.le z hw'⟩
      filter_upwards [hφ _ (Set.mem_insert _ _), eventually_gt_atTop b] with w hw hbw x hx
      obtain ⟨y, hy, hxy⟩ := hb x (by simpa using hw x hx)
      exact (hθ x y).1 hxy w (hy.trans hbw) hx
  -- the elements of `A` give an elementary embedding
  have key {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → A) (hx : φ.Realize x) :
      φ.Realize fun i => u (.inl (x i)) :=
    Formula.realize_relabel.1 <| hu (φ.relabel fun i => .inl (x i)) <|
      Eventually.of_forall fun w => Formula.realize_relabel.2 hx
  let f : A ↪ₑ[L] B := ⟨fun a => u (.inl a), fun n φ x => ⟨fun hx => by_contra fun hx' =>
    Formula.realize_not.1 (key φ.not x (Formula.realize_not.2 hx')) hx, key φ x⟩⟩
  have : B ⊨ L.linearOrderTheory := (f.theory_model_iff _).1 inferInstance
  let _ := L.linearOrderOfModels B
  have hf (a : A) : f a < u (.inr ()) :=
    realize_lt.1 <| hu (lt (.inl a) (.inr ())) <|
      (eventually_gt_atTop a).mono fun w hw => realize_lt.2 hw
  refine ⟨B, inferInstance, inferInstance, inferInstance, f, hB, fun a b hb => ?_, fun hs => ?_⟩
  · rcases hb.eq_or_lt with rfl | hb
    · exact ⟨a, rfl⟩
    · obtain ⟨ψ, rfl | ⟨z, -, rfl⟩, hψ⟩ := huP a b
      · exact absurd (realize_lt.2 hb) hψ
      · exact ⟨z, by_contra fun h => hψ <| Formula.realize_not.2 fun h' =>
          h (Formula.realize_equal.1 h').symm⟩
  · obtain ⟨a, ha⟩ := hs (u (.inr ()))
    exact (hf a).ne ha

/-! ### Uncountable end extensions -/

namespace EndExtension

variable [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] {M : Type}
  [L.Structure M] [LinearOrder M] [L.OrderedStructure M] [NoMaxOrder M]

/-- In an `ℵ₁`-saturated structure that satisfies the collection scheme and has no greatest element
every countable elementary substructure `N` has a countable proper elementary end extension. -/
theorem exists_endExt (hM : L.IsSaturated (ℵ₁ : Cardinal.{0}) M) (h : L.Collection M) {N : Set M}
    (hN : L.MeetsDefinable N) (hNc : N.Countable) (hNe : N.Nonempty) :
    ∃ N' : Set M, L.MeetsDefinable N' ∧ N'.Countable ∧ EndExt N N' ∧ ¬ N' ⊆ N := by
  let S := hN.toElementarySubstructure
  have hS (x : M) : x ∈ S ↔ x ∈ N := mem_toElementarySubstructure hN
  have : Nonempty M := hNe.to_type.map (↑)
  have : Countable S := (_root_.Equiv.subtypeEquivRight hS).countable_iff.2 hNc
  have : L.OrderedStructure S := ⟨fun x => relMap_leSymb (S.subtype ∘ x)⟩
  have : NoTopOrder S := (realize_noTopOrder_iff (L := L)).1 <|
    (S.realize_sentence _).2 <| realize_noTopOrder L M
  have : NoMaxOrder S := NoTopOrder.to_noMaxOrder S
  have hS' : L.Collection S := h.of_elementarilyEquivalent S.elementarilyEquivalent.symm
  obtain ⟨B, _, _, _, g, hB, hg, hgs⟩ := hS'.exists_endExtension
  -- embed the end extension `B` of `N` into `M` over `N`
  obtain ⟨d, hd⟩ := hM.exists_sameType_sumElim (aleph0_le_aleph 1)
    (lift_mk_lt_of_countable aleph0_lt_aleph_one) (lift_mk_lt_of_countable aleph0_lt_aleph_one)
    (a := g) (b := Subtype.val) (g.sameType id |>.symm.trans <| S.subtype.sameType id) (id : B → B)
  let j : B ↪ₑ[L] M := ⟨d, fun n φ x => ((hd.comp Sum.inr).comp x φ).symm⟩
  have hj (s : S) : j (g s) = s := (hd.eq_iff (i := .inr (g s)) (j := .inl s)).1 rfl
  refine ⟨Set.range j, meetsDefinable_range j, Set.countable_range j,
    ⟨fun x hx => ⟨g ⟨x, (hS x).2 hx⟩, hj _⟩, ?_⟩, fun hsub => hgs fun b => ?_⟩
  · rintro x hx _ ⟨b, rfl⟩ hb
    have hb' : j b ≤ j (g ⟨x, (hS x).2 hx⟩) := hb.trans_eq (hj ⟨x, _⟩).symm
    obtain ⟨s, rfl⟩ := hg _ b ((HomClass.strictMono j).le_iff_le.1 hb')
    exact hj s ▸ (hS _).1 s.2
  · refine ⟨⟨j b, (hS _).2 (hsub ⟨b, rfl⟩)⟩, j.injective ?_⟩
    rw [hj]

/-- In an `ℵ₁`-saturated structure that satisfies the collection scheme and has no greatest element
every countable elementary substructure `N₀` has an uncountable elementary end extension in which
there are only countably many elements below every element. -/
theorem exists_uncountable_endExt (hM : L.IsSaturated (ℵ₁ : Cardinal.{0}) M) (h : L.Collection M)
    {N₀ : Set M} (hN₀ : L.MeetsDefinable N₀) (hc : N₀.Countable) (hne : N₀.Nonempty) :
    ∃ N : Set M, L.MeetsDefinable N ∧ EndExt N₀ N ∧ (∀ x ∈ N, {y ∈ N | y < x}.Countable) ∧
      ¬ N.Countable := by
  let X := {N : Set M // L.MeetsDefinable N ∧ EndExt N₀ N ∧ ∀ x ∈ N, {y ∈ N | y < x}.Countable}
  have : Nonempty X := ⟨⟨N₀, hN₀, ⟨subset_rfl, fun _ _ y hy _ => hy⟩, fun x _ =>
    hc.mono fun y hy => hy.1⟩⟩
  obtain ⟨⟨N, hN, hN₀N, hNc⟩, hmax⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun N N' : X => EndExt N.1 N'.1) (fun c hc hne => by
      -- the union of a chain is an end extension of all members of the chain
      have hsub {N : X} (hN : N ∈ c) : EndExt N.1 (⋃₀ (Subtype.val '' c)) := by
        refine ⟨Set.subset_sUnion_of_mem ⟨N, hN, rfl⟩, ?_⟩
        rintro x hx y ⟨_, ⟨N', hN', rfl⟩, hy⟩ hyx
        rcases eq_or_ne N N' with rfl | hNN'
        · exact hy
        · rcases hc hN hN' hNN' with h | h
          · exact h.2 x hx y hy hyx
          · exact h.1 hy
      refine ⟨⟨⋃₀ (Subtype.val '' c), meetsDefinable_sUnion ?_ (hne.image _) ?_, ?_, ?_⟩,
        fun N hN => hsub hN⟩
      · rintro _ ⟨N, hN, rfl⟩ _ ⟨N', hN', rfl⟩ hNN'
        exact (hc hN hN' fun h => hNN' (congrArg _ h)).imp And.left And.left
      · rintro _ ⟨N, -, rfl⟩
        exact N.2.1
      · obtain ⟨N, hN⟩ := hne
        exact N.2.2.1.trans (hsub hN)
      · rintro x ⟨_, ⟨N, hN, rfl⟩, hx⟩
        refine (N.2.2.2 x hx).mono ?_
        exact fun y hy => ⟨(hsub hN).2 x hx y hy.1 hy.2.le, hy.2⟩)
    EndExt.trans
  refine ⟨N, hN, hN₀N, hNc, fun hNc' => ?_⟩
  obtain ⟨N', hN', hN'c, hNN', hN'N⟩ := exists_endExt hM h hN hNc' (hne.mono hN₀N.1)
  exact hN'N (hmax ⟨N', hN', hN₀N.trans hNN', fun x _ => hN'c.mono fun y hy => hy.1⟩ hNN').1

end EndExtension

/-- Every nonempty countable linearly ordered structure without a greatest element that satisfies
the collection scheme has an elementary end extension with `ℵ₁` elements in which there are only
countably many elements below every element. -/
theorem Collection.exists_omegaOne_like [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {A : Type} [L.Structure A] [LinearOrder A]
    [L.OrderedStructure A] [Countable A] [Nonempty A] [NoMaxOrder A] (h : L.Collection A) :
    ∃ (M : Type) (_ : L.Structure M) (_ : LinearOrder M) (_ : L.OrderedStructure M)
      (f : A ↪ₑ[L] M), #M = ℵ₁ ∧ (∀ a : M, (Set.Iio a).Countable) ∧
        ∀ (a : A) (b : M), b ≤ f a → b ∈ Set.range f := by
  classical
  obtain ⟨M, _, ⟨f⟩, hM⟩ := exists_isMonster.{0, 0, 0, 0} (L := L) A ℵ₁
  have : M ⊨ L.linearOrderTheory := (f.theory_model_iff _).1 inferInstance
  let _ := L.linearOrderOfModels M
  have : NoTopOrder M := (realize_noTopOrder_iff (L := L)).1 <|
    (f.map_sentence _).1 <| realize_noTopOrder L A
  have : NoMaxOrder M := NoTopOrder.to_noMaxOrder M
  obtain ⟨N, hN, hfN, hNc, hNu⟩ := exists_uncountable_endExt hM.isSaturated
    (h.of_elementarilyEquivalent f.elementarilyEquivalent) (meetsDefinable_range f)
    (Set.countable_range f) (Set.range_nonempty f)
  let S := hN.toElementarySubstructure
  have hS (x : M) : x ∈ S ↔ x ∈ N := mem_toElementarySubstructure hN
  have : L.OrderedStructure S := ⟨fun x => relMap_leSymb (S.subtype ∘ x)⟩
  let g : A ↪ₑ[L] S := ⟨fun a => ⟨f a, (hS _).2 (hfN.1 ⟨a, rfl⟩)⟩, fun n φ x =>
    (S.subtype.map_formula φ _).symm.trans (f.map_formula φ x)⟩
  have hI (a : S) : (Set.Iio a).Countable := by
    refine ((hNc a ((hS a).1 a.2)).preimage Subtype.val_injective).mono ?_
    exact fun b hb => ⟨(hS b).1 b.2, hb⟩
  have : Uncountable S := not_countable_iff.1 fun hc =>
    hNu ((_root_.Equiv.subtypeEquivRight hS).countable_iff.1 hc)
  refine ⟨S, inferInstance, inferInstance, inferInstance, g, mk_eq_aleph_one hI, hI,
    fun a b hb => ?_⟩
  obtain ⟨a', ha'⟩ := hfN.2 _ ⟨a, rfl⟩ b ((hS b).1 b.2) hb
  exact ⟨a', Subtype.ext ha'⟩

end FirstOrder.Language
