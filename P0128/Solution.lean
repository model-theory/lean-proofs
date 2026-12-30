module

public import Formalized.P0128
public import Formalized.P0128.Graph
public import Formalized.P0128.GroupsForking
public import Formalized.P0128.Pseudofinite
import Formalized.Common.AlgebraicRank
import Formalized.P0128.GroupsOrder
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Finitely axiomatizable ω-categorical supersimple theories from alternating forms

The theorems of `P0128.Challenge` with their proofs. The first part of this file repeats the
definitions of `P0128.Challenge`. Two languages are not repeated: `P0128.mixedLang` comes from
`Formalized.P0128.MixedLanguage`, and the language of groups comes from TauCeti. The comparison of
the two files checks that all definitions are the same.

Then the definitions are compared with those of the library, in which the theorems are proved.

* `simple_iff`, `supersimple_iff`, `suRankOne_iff`, `oneBased_iff`: the notions for theories are
  the same as in the library, where they are defined with the type of a tuple and with the SU-rank.
* `model_spaceTheory_iff`: the theory `Tₙ,ₘ` has the same models as the theory
  `P0128.infiniteMixedTheory` of the library, which is given by axioms.
* `graphStructure_eq`, `groupStructure_eq`: the graph and the groups are the same structures.
* `isCentralProduct_centralPower`: the central product in the library, a quotient of a restricted
  direct product, is a central product in the sense of the statement file. By
  `IsCentralProduct.nonempty_mulEquiv` there is only one such group up to isomorphism.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0128
variable {L : Language.{0, 0}}

/-! ### Definitions of the statement file -/

/-- The theory `T` is **finitely axiomatizable**: some sentence `φ` has the same models. -/
def FinitelyAxiomatizable (T : L.Theory) : Prop :=
  ∃ φ : L.Sentence, ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ T

/-- The theory `T` is **ω-categorical**. -/
def OmegaCategorical (T : L.Theory) : Prop :=
  (∃ (M : Type) (_ : L.Structure M), Infinite M ∧ M ⊨ T) ∧
    ∀ (M N : Type) [L.Structure M] [L.Structure N] [Countable M] [Countable N] [Infinite M]
      [Infinite N], M ⊨ T → N ⊨ T → Nonempty (M ≃[L] N)

/-- The theory `T` is **pseudofinite**: each of its sentences is true in a finite structure. -/
def Pseudofinite (T : L.Theory) : Prop :=
  ∀ φ ∈ T, ∃ (M : Type) (_ : L.Structure M), Finite M ∧ Nonempty M ∧ M ⊨ φ

/-- The theory `T` has the **strict order property**. -/
def StrictOrderProperty (T : L.Theory) : Prop :=
  ∃ (M : Type) (_ : L.Structure M) (_ : M ⊨ T) (r : ℕ) (R : (Fin r → M) → (Fin r → M) → Prop),
    (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧ (∀ x y z, R x y → R y z → R x z) ∧
    (Set.univ : Set M).Definable L {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)} ∧
    ∃ C : Set (Fin r → M), IsChain R C ∧ C.Infinite

/-- The theory `T` is **simple**: no formula `φ(x; y)` has the tree property in a model `M` of
`T`. -/
def Simple (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ (q r : ℕ) (φ : L.Formula (Fin q ⊕ Fin r)),
    ¬ ∃ (k : ℕ) (b : List ℕ → Fin r → M),
      (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
        ¬ ∃ a : Fin q → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
      ∀ s : List ℕ, ∃ a : Fin q → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

section
variable (L) {M : Type} [L.Structure M] {q r : ℕ}

/-- The tuples `a` and `b` have the **same type** over the set `C`. -/
def SameTypeOver (C : Set M) (a b : Fin r → M) : Prop :=
  ∀ D : Set (Fin r → M), C.Definable L D → (a ∈ D ↔ b ∈ D)

variable {L}

/-- The formula `φ(x; b)` **divides** over the set `C`. -/
def Divides (φ : L.Formula (Fin q ⊕ Fin r)) (b : Fin r → M) (C : Set M) : Prop :=
  ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → Fin r → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
    ∀ I : Finset ℕ, I.card = k → ¬ ∃ a : Fin q → N, ∀ i ∈ I, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`. -/
def Forks (φ : L.Formula (Fin q ⊕ Fin r)) (b : Fin r → M) (C : Set M) : Prop :=
  ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (s : ℕ) (n : Fin s → ℕ)
    (ψ : ∀ l, L.Formula (Fin q ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
    ∀ a : Fin q → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L)

/-- The sets `A` and `B` are **independent** over the set `C`. -/
def Independent (A C B : Set M) : Prop :=
  ∀ (q r : ℕ) (φ : L.Formula (Fin q ⊕ Fin r)) (a : Fin q → M) (b : Fin r → M),
    (∀ i, a i ∈ A) → (∀ i, b i ∈ B ∪ C) → φ.Realize (Sum.elim a b) → ¬ Forks φ b C

/-- The **algebraic closure** `acl(C)`. -/
def acl (C : Set M) : Set M := {x | ∃ D : Set M, C.Definable₁ L D ∧ D.Finite ∧ x ∈ D}

end

/-- The theory `T` is **supersimple**. -/
def Supersimple (T : L.Theory) : Prop :=
  Simple T ∧ ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ A B : Set M, A.Finite →
    ∃ C ⊆ B, C.Finite ∧ Independent L A C B

/-- The theory `T`, with infinite models, has **SU-rank one**. -/
def SURankOne (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ (a : M) (B C : Set M), C ⊆ B →
    ¬ Independent L {a} C B → a ∈ acl L B

/-- The theory `T` is **one-based**, in a strong form. -/
def OneBased (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ A B : Set M,
    Independent L (acl L A) (acl L A ∩ acl L B) (acl L B)

/-- The structure `V` is an **`(n, m)`-space that satisfies (S)**. -/
def IsSpace (F : Type) [Field F] (n m : ℕ) (V : Type) [(mixedLang F n m).Structure V] : Prop :=
  ∃ (_ : AddCommGroup V) (_ : Module F V) (B : Fin n → LinearMap.BilinForm F V)
    (f : Fin m → V →ₗ[F] F), (∀ i x, B i x x = 0) ∧
    (∀ (a : Fin n → V) (l : Fin m → F), a ≠ 0 ∨ l ≠ 0 →
      ∃ x, ∑ i, B i x (a i) + ∑ j, l j * f j x ≠ 0) ∧
    funMap (L := mixedLang F n m) MixedFunc.zero ![] = (0 : V) ∧
    (∀ x y : V, funMap (L := mixedLang F n m) MixedFunc.add ![x, y] = x + y) ∧
    (∀ (c : F) (x : V), funMap (L := mixedLang F n m) (MixedFunc.smul c) ![x] = c • x) ∧
    (∀ i c (x y : V), RelMap (L := mixedLang F n m) (MixedRel.form i c) ![x, y] ↔ B i x y = c) ∧
    ∀ j c (x : V), RelMap (L := mixedLang F n m) (MixedRel.func j c) ![x] ↔ f j x = c

/-- The theory `Tₙ,ₘ` of all infinite `(n, m)`-spaces that satisfy (S). -/
def spaceTheory (F : Type) [Field F] (n m : ℕ) : (mixedLang F n m).Theory :=
  {φ | ∀ (V : Type) [(mixedLang F n m).Structure V], IsSpace F n m V → Infinite V → V ⊨ φ}

/-- The graph `Γ` on the finite sets of natural numbers as a structure in the language of graphs. -/
instance graphStructure : Language.graph.Structure (Finset ℕ) :=
  (SimpleGraph.fromRel fun X Y : Finset ℕ => Odd (X ∩ Y).card).structure

/-- Every group is a structure for the language of groups, with the usual meaning of the symbols. -/
instance groupStructure (G : Type) [Group G] : Language.group.Structure G where
  funMap
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .mul, x => x 0 * x 1
  RelMap := nofun

/-- The group `G` is the **central product** `M(ω)` of countably infinitely many copies of the group
`M` over its centre. -/
def IsCentralProduct (M G : Type) [Group M] [Group G] : Prop :=
  ∃ j : ℕ → M →* G, (∀ i, Function.Injective (j i)) ∧ Subgroup.closure {g | ∃ i x, j i x = g} = ⊤ ∧
    ∀ i k, i ≠ k → ∀ x y : M, j i x * j k y = j k y * j i x ∧
      (j i x = j k y ↔ x = y ∧ x ∈ Subgroup.center M)

/-! ### The definitions of the statement file and those of the library -/

section Definitions

variable {M : Type} [L.Structure M] {q r : ℕ} {A B C : Set M}

/-- Two tuples have the same type in the sense of the statement file if and only if they satisfy the
same formulas with parameters from `C`. -/
theorem sameTypeOver_iff {a b : Fin r → M} :
    SameTypeOver L C a b ↔ L.SameTypeOver C a b := by
  constructor
  · intro h φ
    exact h {x | φ.Realize (Sum.elim x (↑))} (Set.definable_iff_exists_formula_sum.2
      ⟨φ.relabel Sum.swap, by simp only [Formula.realize_relabel, Sum.elim_swap]⟩)
  · intro h D hD
    obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 hD
    have := h (φ.relabel Sum.swap)
    rwa [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this

theorem divides_iff {φ : L.Formula (Fin q ⊕ Fin r)} {b : Fin r → M} :
    Divides φ b C ↔ φ.Divides b C := by
  simp only [Divides, Formula.Divides, sameTypeOver_iff]

theorem forks_iff {φ : L.Formula (Fin q ⊕ Fin r)} {b : Fin r → M} :
    Forks φ b C ↔ φ.Forks b C := by
  simp only [Forks, Formula.Forks, divides_iff]

/-- Independence in the words of the library: the type of a finite tuple from `A` over `B ∪ C` does
not fork over `C`. -/
theorem independent_iff_not_typeForks : Independent L A C B ↔
    ∀ (q : ℕ) (a : Fin q → M), (∀ i, a i ∈ A) → ¬ L.TypeForks a (B ∪ C) C := by
  simp only [Independent, TypeForks, forks_iff]
  exact ⟨fun h q a ha ⟨r, φ, b, hb, hφ, hf⟩ => h q r φ a b ha hb hφ hf,
    fun h q r φ a b ha hb hφ hf => h q a ha ⟨r, φ, b, hb, hφ, hf⟩⟩

/-- If the type of a tuple whose entries are entries of `a` forks, then the type of `a` forks. -/
theorem typeForks_of_comp {a : Fin q → M} {g : Fin r → Fin q} (h : L.TypeForks (a ∘ g) B C) :
    L.TypeForks a B C := by
  have hr {N : Type} [L.Structure N] {k : ℕ} (χ : L.Formula (Fin r ⊕ Fin k)) (x : Fin q → N)
      (y : Fin k → N) : (χ.relabel (Sum.map g id)).Realize (Sum.elim x y) ↔
        χ.Realize (Sum.elim (x ∘ g) y) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  obtain ⟨n, φ, b, hb, hφ, N, _, e, s, k, ψ, d, hd, hψ⟩ := h
  refine ⟨n, φ.relabel (Sum.map g id), b, hb, (hr φ a b).2 hφ, N, inferInstance, e, s, k,
    fun l => (ψ l).relabel (Sum.map g id), d, fun l => ?_, fun x hx => ?_⟩
  · obtain ⟨N', _, e', m, c, hc, hm⟩ := hd l
    exact ⟨N', inferInstance, e', m, c, hc, fun I hI ⟨x, hx⟩ =>
      hm I hI ⟨x ∘ g, fun i hi => (hr _ _ _).1 (hx i hi)⟩⟩
  · obtain ⟨l, hl⟩ := hψ (x ∘ g) ((hr _ _ _).1 hx)
    exact ⟨l, (hr _ _ _).2 hl⟩

/-- A finite set given as the set of the entries of a tuple is independent from `B` over `C` if and
only if the type of the tuple does not fork. -/
theorem independent_range_iff {a : Fin q → M} :
    Independent L (Set.range a) C B ↔ ¬ L.TypeForks a (B ∪ C) C := by
  refine independent_iff_not_typeForks.trans ⟨fun h => h q a fun i => ⟨i, rfl⟩, ?_⟩
  intro h r a' ha'
  choose g hg using ha'
  obtain rfl : a ∘ g = a' := funext hg
  exact fun h' => h (typeForks_of_comp h')

theorem acl_eq_acl : acl L C = L.acl M C := rfl

end Definitions

section Theories

variable {T T' : L.Theory}

theorem simple_iff : Simple T ↔ T.IsSimple :=
  ⟨fun h m n φ ⟨M, _, _, hM, hφ⟩ => h M hM m n φ hφ,
    fun h M _ _ hM m n φ hφ => h m n φ ⟨M, inferInstance, inferInstance, hM, hφ⟩⟩

theorem supersimple_iff : Supersimple T ↔ T.IsSupersimple := by
  refine and_congr simple_iff ⟨fun h M _ _ hM q a B => ?_, fun h M _ _ hM A B hA => ?_⟩
  · obtain ⟨C, hC, hC', h⟩ := h M hM (Set.range a) B (Set.finite_range a)
    rw [independent_range_iff, Set.union_eq_self_of_subset_right hC] at h
    exact ⟨C, hC, hC', h⟩
  · obtain ⟨q, a, -, rfl⟩ := hA.fin_param
    obtain ⟨C, hC, hC', h⟩ := h M q a B
    exact ⟨C, hC, hC', by rwa [independent_range_iff, Set.union_eq_self_of_subset_right hC]⟩

/-- A theory has SU-rank one in the sense of the statement file if and only if no type of a single
element has SU-rank at least `2` in the sense of the library. -/
theorem suRankOne_iff : SURankOne T ↔ ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T →
    ∀ (a : M) (C : Set M), ¬ L.SURankGE 2 (fun _ : Fin 1 => a) C := by
  constructor
  · rintro h M _ _ hM a C ⟨N, _, e, a', B, hC, -, hf, hr⟩
    obtain ⟨b, rfl⟩ : ∃ b, a' = fun _ => b :=
      ⟨a' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    have : Nonempty N := ⟨b⟩
    refine Language.suRankGE_one_iff.1 hr (h N (e.theory_model_iff T |>.1 hM) b B _ hC ?_)
    rwa [← Set.range_const (ι := Fin 1) (c := b), independent_range_iff, not_not,
      Set.union_eq_self_of_subset_right hC]
  · intro h M _ _ hM a B C hC hf
    rw [← Set.range_const (ι := Fin 1) (c := a), independent_range_iff, not_not,
      Set.union_eq_self_of_subset_right hC] at hf
    by_contra ha
    exact h M hM a C ((Language.suRankGE_one_iff.2 ha).succ hf hC)

/-- One-based theories in the words of the library. -/
theorem oneBased_iff : OneBased T ↔ ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T →
    ∀ (A B : Set M) (k : ℕ) (a : Fin k → M), (∀ i, a i ∈ L.acl M A) →
      ¬ L.TypeForks a (L.acl M B) (L.acl M A ∩ L.acl M B) := by
  have h (M : Type) [L.Structure M] (A B : Set M) :
      Independent L (acl L A) (acl L A ∩ acl L B) (acl L B) ↔
        ∀ (k : ℕ) (a : Fin k → M), (∀ i, a i ∈ L.acl M A) →
          ¬ L.TypeForks a (L.acl M B) (L.acl M A ∩ L.acl M B) := by
    rw [independent_iff_not_typeForks, Set.union_eq_self_of_subset_right Set.inter_subset_right]
    rfl
  simp only [OneBased, h]

/-- A simple theory does not have the strict order property. -/
theorem not_strictOrderProperty_of_simple (hT : Simple T) : ¬ StrictOrderProperty T := by
  rintro ⟨M, _, _, r, R, h₁, h₂, h₃, h₄, C, hC, hC'⟩
  have : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hC' (Set.toFinite C)
  exact hC' ((simple_iff.1 hT).finite_of_isChain h₁ h₃ h₂ h₄ hC)

/-- The properties in the theorems depend only on the models of a theory. -/
theorem properties_of_models (h : ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → M ⊨ T')
    (hT : Supersimple T' ∧ SURankOne T' ∧ OneBased T') :
    Supersimple T ∧ SURankOne T ∧ OneBased T :=
  ⟨⟨fun M _ _ hM => hT.1.1 M (h M hM), fun M _ _ hM => hT.1.2 M (h M hM)⟩,
    fun M _ _ hM => hT.2.1 M (h M hM), fun M _ _ hM => hT.2.2 M (h M hM)⟩

end Theories

/-! ### The spaces -/

section Spaces

variable {F : Type} [Field F] {n m : ℕ} {V : Type} [(mixedLang F n m).Structure V]

theorem isSpace_iff : IsSpace F n m V ↔ ∃ (_ : AddCommGroup V) (_ : Module F V)
    (H : MixedForms F (Fin n) (Fin m) V), RepresentsMixed H ∧ H.Separates := by
  constructor
  · rintro ⟨_, _, B, f, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    refine ⟨_, _, ⟨⟨B, h₁⟩, f⟩, ⟨fun x => ?_, fun x => ?_, fun c x => ?_, fun i c x => ?_,
      fun j c x => ?_⟩, h₂⟩
    · rw [← h₃]; exact congrArg _ (Subsingleton.elim _ _)
    · rw [← h₄]; exact congrArg _ (List.ofFn_inj.1 rfl)
    · rw [← h₅]; exact congrArg _ (List.ofFn_inj.1 rfl)
    · rw [← h₆]; exact iff_of_eq (congrArg _ (List.ofFn_inj.1 rfl))
    · rw [← h₇]; exact iff_of_eq (congrArg _ (List.ofFn_inj.1 rfl))
  · rintro ⟨_, _, H, h, h₂⟩
    exact ⟨_, _, H.B, H.f, H.alt, h₂, h.funMap_zero _, fun _ _ => h.funMap_add _,
      fun _ _ => h.funMap_smul _ _, fun _ _ _ _ => h.relMap_form _ _ _,
      fun _ _ _ => h.relMap_func _ _ _⟩

/-- If `n ≥ 2`, or if `n = 1` and `m ≥ 1`, then all spaces `V ≠ 0` that satisfy (S) are infinite. -/
theorem infinite_of_isSpace (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) (hV : IsSpace F n m V) [Nontrivial V] :
    Infinite V := by
  obtain ⟨_, _, H, -, hH⟩ := isSpace_iff.1 hV
  exact hH.infinite_of_le h

variable [Finite F]

theorem model_infiniteMixedTheory_iff_isSpace :
    V ⊨ infiniteMixedTheory F n m ↔ IsSpace F n m V ∧ Infinite V := by
  rw [model_infiniteMixedTheory_iff, isSpace_iff]
  exact ⟨fun ⟨_, _, H, h₁, h₂, h₃⟩ => ⟨⟨_, _, H, h₁, h₂⟩, h₃⟩,
    fun ⟨⟨_, _, H, h₁, h₂⟩, h₃⟩ => ⟨_, _, H, h₁, h₂, h₃⟩⟩

theorem model_mixedTheory_iff_isSpace :
    V ⊨ mixedTheory F n m ↔ IsSpace F n m V ∧ Nontrivial V := by
  rw [model_mixedTheory_iff, isSpace_iff]
  exact ⟨fun ⟨_, _, H, h₁, h₂, h₃⟩ => ⟨⟨_, _, H, h₁, h₃⟩, h₂⟩,
    fun ⟨⟨_, _, H, h₁, h₃⟩, h₂⟩ => ⟨_, _, H, h₁, h₂, h₃⟩⟩

omit [Finite F] in
/-- The substructure that is generated by a set is the subspace that is generated by it. -/
theorem coe_closure_eq_span [AddCommGroup V] [Module F V] {H : MixedForms F (Fin n) (Fin m) V}
    (hH : RepresentsMixed H) (S : Set V) :
    (Substructure.closure (mixedLang F n m) S : Set V) = Submodule.span F S := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · let U : (mixedLang F n m).Substructure V :=
      { carrier := Submodule.span F S
        fun_mem := fun {k} f => by
          match k, f with
          | _, .zero => exact fun x _ => Set.mem_of_eq_of_mem (hH.funMap_zero x) (zero_mem _)
          | _, .add => exact fun x hx =>
              Set.mem_of_eq_of_mem (hH.funMap_add x) (add_mem (hx 0) (hx 1))
          | _, .smul c => exact fun x hx =>
              Set.mem_of_eq_of_mem (hH.funMap_smul c x) (Submodule.smul_mem _ c (hx 0)) }
    exact (Substructure.closure_le (S := U)).2 Submodule.subset_span
  · let W := Substructure.closure (mixedLang F n m) S
    change x ∈ W
    induction hx using Submodule.span_induction with
    | mem x hx => exact Substructure.subset_closure hx
    | zero => exact Set.mem_of_eq_of_mem (hH.funMap_zero ![]).symm (W.fun_mem _ _ fun i => i.elim0)
    | add x y _ _ hx hy =>
      exact Set.mem_of_eq_of_mem (hH.funMap_add ![x, y]).symm
        (W.fun_mem _ _ (Fin.forall_fin_two.2 ⟨hx, hy⟩))
    | smul c x _ hx =>
      exact Set.mem_of_eq_of_mem (hH.funMap_smul c ![x]).symm
        (W.fun_mem _ _ (Fin.forall_fin_one.2 hx))

/-- Every axiom of the theory of the library belongs to the theory `Tₙ,ₘ`. -/
theorem infiniteMixedTheory_subset : infiniteMixedTheory F n m ⊆ spaceTheory F n m :=
  fun φ hφ _ _ hV hV' =>
    (Theory.model_iff _).1 (model_infiniteMixedTheory_iff_isSpace.2 ⟨hV, hV'⟩) φ hφ

/-- The theory `Tₙ,ₘ` and the theory of the library have the same models, the infinite spaces that
satisfy (S). -/
theorem model_spaceTheory_iff : V ⊨ spaceTheory F n m ↔ V ⊨ infiniteMixedTheory F n m := by
  refine ⟨fun h => h.mono infiniteMixedTheory_subset, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := model_infiniteMixedTheory_iff_isSpace.1 h
  exact (Theory.model_iff _).2 fun φ hφ => hφ V h₁ h₂

end Spaces

theorem theory_of_spaces (F : Type) [Field F] [Finite F] (n m : ℕ) :
    let T := spaceTheory F n m
    T.IsComplete ∧ OmegaCategorical T ∧ Supersimple T ∧ SURankOne T ∧ OneBased T ∧
    (FinitelyAxiomatizable T ↔ 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) ∧
    (Pseudofinite T ↔ n = 0 ∨ n = 1 ∧ m = 0) ∧
    (2 ≤ n ∨ n = 1 ∧ 1 ≤ m → ∀ (V : Type) [(mixedLang F n m).Structure V],
      V ⊨ T ↔ IsSpace F n m V ∧ Nontrivial V) ∧
    ∀ (r : ℕ) (φ : (mixedLang F n m).Formula (Fin r)),
      ∃ ψ : (mixedLang F n m).Formula (Fin r), ψ.IsQF ∧ φ ⇔[T] ψ := by
  obtain ⟨h₁, h₂, ⟨M, _, -, hM⟩, h₄, h₅, -, h₆, h₇, -, h₈⟩ := properties_infiniteMixedTheory F n m
  have hfa (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) (V : Type) [(mixedLang F n m).Structure V] :
      V ⊨ spaceTheory F n m ↔ IsSpace F n m V ∧ Nontrivial V := by
    rw [model_spaceTheory_iff, model_infiniteMixedTheory_iff_isSpace]
    refine and_congr_right fun hV => ⟨fun _ => inferInstance, fun _ => infinite_of_isSpace h hV⟩
  have hprop := properties_of_models (T := spaceTheory F n m)
    (fun M _ _ => model_spaceTheory_iff.1) ⟨supersimple_iff.2 h₅,
      suRankOne_iff.2 fun M _ _ hM a C => (h₆ M hM a C).1, oneBased_iff.2 fun M _ _ => h₇ M⟩
  have hinf := (model_infiniteMixedTheory_iff_isSpace.1 hM).2
  have hM' := model_spaceTheory_iff.2 hM
  refine ⟨⟨Theory.Model.isSatisfiable M, fun φ => ?_⟩, ⟨⟨M, inferInstance, hinf, hM'⟩, ?_⟩,
    hprop.1, hprop.2.1, hprop.2.2, ⟨?_, fun h => ⟨mixedAxiom F n m, fun V _ _ => ?_⟩⟩,
    ⟨fun h => ?_, fun h φ hφ => ?_⟩, hfa, fun r φ => ?_⟩
  · -- complete
    exact (h₁.2 φ).imp (Theory.models_of_models_theory fun ψ hψ =>
      Theory.models_sentence_of_mem (infiniteMixedTheory_subset hψ))
      (Theory.models_of_models_theory fun ψ hψ =>
        Theory.models_sentence_of_mem (infiniteMixedTheory_subset hψ))
  · -- categorical
    intro N N' _ _ _ _ _ _ hN hN'
    have := model_spaceTheory_iff.1 hN
    have := model_spaceTheory_iff.1 hN'
    exact h₂ (.of (infiniteMixedTheory F n m) N) (.of (infiniteMixedTheory F n m) N')
      (Cardinal.mk_eq_aleph0 N) (Cardinal.mk_eq_aleph0 N')
  · -- finitely axiomatizable only in the cases of the table
    rintro ⟨φ, hφ⟩
    refine (finitelyAxiomatizable_iff F n m).1 ⟨{φ}, Set.finite_singleton _, fun ψ => ?_⟩
    simp only [Theory.models_sentence_iff]
    refine ⟨fun h N => ?_, fun h N => ?_⟩
    · have := (hφ N).2 (model_spaceTheory_iff.2 N.is_model)
      have : N ⊨ ({φ} : (mixedLang F n m).Theory) := Theory.model_singleton_iff.2 this
      exact h (.of {φ} N)
    · have := model_spaceTheory_iff.1 ((hφ N).1 (Theory.model_singleton_iff.1 N.is_model))
      exact h (.of (infiniteMixedTheory F n m) N)
  · -- the axiom
    rw [hfa h, ← model_mixedTheory_iff_isSpace, mixedTheory, Theory.model_singleton_iff]
  · -- pseudofinite only in the other cases
    by_contra h'
    have h'' : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m := by omega
    obtain ⟨V, _, h₁, -, hV⟩ := h (mixedAxiom F n m) fun _ _ hV _ =>
      Theory.model_singleton_iff.1 (model_mixedTheory_iff_isSpace.2 ⟨hV, inferInstance⟩)
    obtain ⟨hV, _⟩ := model_mixedTheory_iff_isSpace.1 (Theory.model_singleton_iff.2 hV)
    exact not_finite_iff_infinite.2 (infinite_of_isSpace h'' hV) h₁
  · refine (h₈ h).1 φ (Theory.models_sentence_iff.2 fun N => ?_)
    exact (Theory.model_iff _).1 (model_spaceTheory_iff.2 N.is_model) φ hφ
  · -- quantifier elimination
    obtain ⟨ψ, hψ, h⟩ := ((infiniteMixedTheory F n m).isQFEquivalent_iff φ).1
      ((Theory.hasQuantifierElimination_iff _).1 h₄ φ)
    exact ⟨ψ, hψ, Theory.models_of_models_theory (fun χ hχ =>
      Theory.models_sentence_of_mem (infiniteMixedTheory_subset hχ)) h⟩

theorem independent_iff (F : Type) [Field F] [Finite F] (n m : ℕ) (V : Type)
    [(mixedLang F n m).Structure V] (hV : V ⊨ spaceTheory F n m) (A B C : Set V) :
    let span (S : Set V) : Set V := Substructure.closure (mixedLang F n m) S
    acl (mixedLang F n m) C = span C ∧
      (Independent (mixedLang F n m) A C B ↔ span (A ∪ C) ∩ span (B ∪ C) = span C) := by
  have hT := isSpaceTheory_infiniteMixedTheory.{0} (K := F) (n := n) (m := m)
  have hV' := model_spaceTheory_iff.1 hV
  obtain ⟨_, _, H, hH⟩ := model_infiniteMixedTheory_iff.1 hV'
  have hacl (S : Set V) : (Substructure.closure (mixedLang F n m) S : Set V) =
      (mixedLang F n m).acl V S := (coe_closure_eq_span hH.1 S).trans (hT.acl_eq_span hV' hH S).symm
  have hspan (S : Set V) : (mixedLang F n m).acl V S = Submodule.span F S := hT.acl_eq_span hV' hH S
  refine ⟨(hacl C).symm, ?_⟩
  simp only [hacl]
  rw [independent_iff_not_typeForks]
  have hf {q : ℕ} (a : Fin q → V) : ¬ (mixedLang F n m).TypeForks a (B ∪ C) C ↔
      (mixedLang F n m).acl V (Set.range a ∪ C) ∩ (mixedLang F n m).acl V (B ∪ C) =
        (mixedLang F n m).acl V C := by
    rw [hT.typeForks_iff hV' a Set.subset_union_right, not_not]
  simp only [hf, hspan]
  have hsub (S : Set V) : (Submodule.span F C : Set V) ⊆ Submodule.span F (S ∪ C) :=
    Submodule.span_mono Set.subset_union_right
  refine ⟨fun h => Set.Subset.antisymm ?_ (Set.subset_inter (hsub A) (hsub B)), fun h q a ha =>
    Set.Subset.antisymm ?_ (Set.subset_inter (hsub _) (hsub B))⟩
  · -- finitely many elements of `A` are enough
    classical
    rintro x ⟨hxA, hxB⟩
    obtain ⟨S, hS, hx⟩ := Submodule.mem_span_finite_of_mem_span hxA
    obtain ⟨q, a, -, ha⟩ := (S.finite_toSet.inter_of_left A).fin_param
    rw [← h q a fun i => (ha ▸ Set.mem_range_self i : a i ∈ (S : Set V) ∩ A).2, ha]
    refine ⟨Submodule.span_mono (fun y hy => ?_) hx, hxB⟩
    exact (hS hy).imp (fun hyA => ⟨hy, hyA⟩) id
  · refine (Set.inter_subset_inter_left _ (Submodule.span_mono ?_)).trans h.subset
    exact Set.union_subset_union_left _ (Set.range_subset_iff.2 ha)

/-! ### The graph -/

/-- The structure of the statement file is the one of the library. -/
theorem graphStructure_eq : graphStructure = finsetGraphStructure ℕ := by
  have h : (SimpleGraph.fromRel fun X Y : Finset ℕ => Odd (X ∩ Y).card) = parityGraph ℕ := by
    ext X Y
    simp only [SimpleGraph.fromRel_adj, parityGraph, Finset.inter_comm Y X, or_self]
  exact congrArg SimpleGraph.structure h

theorem theory_of_graph :
    let T := Language.graph.completeTheory (Finset ℕ)
    FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Supersimple T ∧ SURankOne T ∧ OneBased T := by
  obtain ⟨h₁, h₂, -, h₃, h₄, h₅, -, h₆, h₇⟩ := properties_graphAxioms.{0}
  have hT : Language.graph.completeTheory (Finset ℕ) = {ψ | graphAxioms ⊨ᵇ ψ} :=
    graphStructure_eq ▸ h₂ ℕ
  have hM (M : Type) [Language.graph.Structure M] [Nonempty M] :
      M ⊨ Language.graph.completeTheory (Finset ℕ) ↔ M ⊨ graphAxioms := by
    rw [hT]
    refine ⟨fun h => h.mono fun ψ hψ => Theory.models_sentence_of_mem hψ, fun h => ?_⟩
    exact (Theory.model_iff _).2 fun ψ (hψ : graphAxioms ⊨ᵇ ψ) => hψ.realize_sentence M
  have hprop := properties_of_models (T := Language.graph.completeTheory (Finset ℕ))
    (fun M _ _ => (hM M).1) ⟨supersimple_iff.2 h₅,
      suRankOne_iff.2 fun M _ _ hM a C => (h₆ M hM a C).1, oneBased_iff.2 h₇⟩
  refine ⟨⟨BoundedFormula.iInf fun ψ : h₁.toFinset => ψ.1, fun M _ _ => ?_⟩,
    ⟨⟨Finset ℕ, inferInstance, inferInstance, inferInstance⟩, ?_⟩, hprop⟩
  · rw [hM, Theory.model_iff]
    simp [Sentence.Realize, Formula.Realize]
  · intro M N _ _ _ _ _ _ hM' hN'
    have := (hM M).1 hM'
    have := (hM N).1 hN'
    exact h₃ (.of graphAxioms M) (.of graphAxioms N) (Cardinal.mk_eq_aleph0 M)
      (Cardinal.mk_eq_aleph0 N)

/-! ### The question of Lippel and the conjecture of Macpherson -/

theorem exists_finitely_axiomatizable_simple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Finite L.Symbols ∧ T.IsComplete ∧
      FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Simple T := by
  obtain ⟨h₁, h₂, h₃, -⟩ := theory_of_graph
  refine ⟨Language.graph, Language.graph.completeTheory (Finset ℕ), ?_,
    completeTheory.isComplete _ _, h₁, h₂, h₃.1⟩
  refine Finite.of_surjective (fun _ : Unit => Sum.inr ⟨2, graphRel.adj⟩) ?_
  rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
  exact ⟨(), rfl⟩

theorem not_forall_strictOrderProperty :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols → T.IsComplete →
      FinitelyAxiomatizable T → OmegaCategorical T → StrictOrderProperty T := by
  intro h
  obtain ⟨L, T, h₁, h₂, h₃, h₄, h₅⟩ := exists_finitely_axiomatizable_simple
  exact not_strictOrderProperty_of_simple h₅ (h L T Finite.to_countable h₂ h₃ h₄)

/-! ### The central product -/

section CentralProduct

open Subgroup
open scoped commutatorElement

variable {M G : Type} [Group M] [Group G] {p : ℕ}

/-- The subgroup that is generated by the images of the homomorphisms `jᵢ`. -/
theorem closure_eq_iSup_range (j : ℕ → M →* G) :
    closure {g | ∃ i x, j i x = g} = ⨆ i, (j i).range := by
  refine le_antisymm ((closure_le _).2 ?_) (iSup_le fun i => ?_)
  · rintro _ ⟨i, x, rfl⟩
    exact mem_iSup_of_mem i ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact subset_closure ⟨i, x, rfl⟩

/-- The group `CentralPower ℕ (center M) le_rfl` of the library, a quotient of the restricted direct
product, is a central product in the sense of the statement file. -/
theorem isCentralProduct_centralPower :
    IsCentralProduct M (CentralPower ℕ (center M) le_rfl) := by
  let j (i : ℕ) : M →* CentralPower ℕ (center M) le_rfl :=
    (QuotientGroup.mk' (amalgam ℕ (center M) le_rfl)).comp (CentralPower.single i)
  have hj (i : ℕ) : Function.Injective (j i) := (injective_iff_map_eq_one _).2 fun g hg =>
    CentralPower.eq_one_of_single_mem ((QuotientGroup.eq_one_iff _).1 hg)
  have hcomm {i k : ℕ} (hik : i ≠ k) (x y : M) : j i x * j k y = j k y * j i x := by
    refine commutatorElement_eq_one_iff_mul_comm.1 ((map_commutatorElement
      (QuotientGroup.mk' (amalgam ℕ (center M) le_rfl)) _ _).symm.trans ?_)
    rw [CentralPower.commutator_single, CentralPower.single_apply, ite_eq_right hik.symm,
      commutatorElement_one_left, map_one, map_one]
  have hcenter (i k : ℕ) {z : M} (hz : z ∈ center M) : j i z = j k z := by
    have h (i : ℕ) : CentralPower.single i z ∈ familiesIn ℕ (center M) := fun k => by
      rw [CentralPower.single_apply]
      split_ifs
      exacts [hz, one_mem _]
    refine QuotientGroup.eq.2 ⟨(⟨CentralPower.single i z, h i⟩ : familiesIn ℕ (center M))⁻¹ *
      ⟨CentralPower.single k z, h k⟩, ?_, rfl⟩
    refine MonoidHom.mem_ker.2 (Subtype.ext ?_)
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, CentralPower.familyProd_single,
      CentralPower.familyProd_single, inv_mul_cancel, Subgroup.coe_one]
  refine ⟨j, hj, ?_, fun i k hik x y => ⟨hcomm hik x y, fun h => ?_, ?_⟩⟩
  · -- the copies generate the group: induction on the support of a family
    rw [closure_eq_iSup_range]
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    suffices ∀ (s : Finset ℕ) (x : restrictedPower ℕ M), Function.mulSupport x.1 ⊆ s →
        (x : CentralPower ℕ (center M) le_rfl) ∈ ⨆ i, (j i).range from
      have hx : (Function.mulSupport x.1).Finite := x.2
      this hx.toFinset x hx.coe_toFinset.ge
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = 1 := Subtype.ext (Function.mulSupport_eq_empty_iff.1 (by simpa using hx))
      rw [this]
      exact one_mem _
    | insert i s _ ih =>
      intro x hx
      let y := (CentralPower.single i (x.1 i))⁻¹ * x
      have hy : Function.mulSupport y.1 ⊆ s := by
        intro k hk
        have hyk : y.1 k = ((CentralPower.single i (x.1 i)).1 k)⁻¹ * x.1 k := rfl
        rw [Function.mem_mulSupport, hyk, CentralPower.single_apply] at hk
        split_ifs at hk with h
        · exact (hk (by rw [h, inv_mul_cancel])).elim
        · rw [inv_one, one_mul] at hk
          exact (Finset.mem_insert.1 (hx hk)).resolve_left h
      have hxy : x = CentralPower.single i (x.1 i) * y := (mul_inv_cancel_left _ _).symm
      rw [hxy, QuotientGroup.mk_mul]
      exact mul_mem (mem_iSup_of_mem i ⟨x.1 i, rfl⟩) (ih y hy)
  · have hx : x ∈ center M := mem_center_iff.2 fun z => hj i (by
      rw [map_mul, map_mul, h, hcomm hik z y])
    exact ⟨hj k ((hcenter k i hx).trans h), hx⟩
  · rintro ⟨rfl, hx⟩
    exact hcenter i k hx

/-- Let `M` be a group whose centre has `p` elements, such that all `p`-th powers and all
commutators are central, and such that `x ^ p ≠ 1` for some `x`. Then every central product `M(ω)`
has the property that is studied in the library. -/
theorem IsCentralProduct.powerNotInner (h : IsCentralProduct M G) (hc : Nat.card (center M) = p)
    (hpow : ∀ x : M, x ^ p ∈ center M) (hcomm : ∀ x y : M, ⁅x, y⁆ ∈ center M)
    (hx : ∃ x : M, x ^ p ≠ 1) : PowerNotInner p G := by
  obtain ⟨j, hj, hgen, hjk⟩ := h
  rw [closure_eq_iSup_range] at hgen
  -- the products of elements of the first `N` copies
  have hcm (N : ℕ) : Pairwise fun i k : Fin N => ∀ x y : M, Commute (j i x) (j k y) :=
    fun i k hik x y => (hjk i k (Fin.val_ne_of_ne hik) x y).1
  let ψ (N : ℕ) : (Fin N → M) →* G := MonoidHom.noncommPiCoprod (fun i : Fin N => j i) (hcm N)
  have hψ (N : ℕ) (i : Fin N) (y : M) : ψ N (Pi.mulSingle i y) = j i y :=
    MonoidHom.noncommPiCoprod_mulSingle ..
  have hrange (N : ℕ) : (ψ N).range = ⨆ i : Fin N, (j i).range := MonoidHom.noncommPiCoprod_range _
  have hmono : Monotone fun N => (ψ N).range := fun N N' hN => by
    simp only [hrange]
    exact iSup_le fun i => le_iSup_of_le (Fin.castLE hN i) le_rfl
  have hall (g : G) : ∃ N, g ∈ (ψ N).range := by
    have hg : g ∈ ⨆ N, (ψ N).range := by
      have : ⨆ i, (j i).range ≤ ⨆ N, (ψ N).range := iSup_le fun i => le_iSup_of_le (i + 1) (by
        rw [hrange]
        exact le_iSup_of_le (Fin.last i) le_rfl)
      exact this (hgen ▸ mem_top g)
    exact (mem_iSup_of_directed hmono.directed_le).1 hg
  -- the centre
  have hcopy {z : M} (hz : z ∈ center M) (i : ℕ) : j i z = j 0 z := by
    obtain rfl | hi := eq_or_ne i 0
    · rfl
    · exact (hjk i 0 hi z z).2.2 ⟨rfl, hz⟩
  have hZ {z : M} (hz : z ∈ center M) : j 0 z ∈ center G := by
    have h : ⨆ i, (j i).range ≤ centralizer {j 0 z} := iSup_le fun i => by
      rintro _ ⟨y, rfl⟩
      rw [mem_centralizer_singleton_iff, ← hcopy hz i]
      exact (show Commute y z from mem_center_iff.1 hz y).map (j i)
    exact mem_center_iff.2 fun g => mem_centralizer_singleton_iff.1 (h (hgen ▸ mem_top g))
  have hprod {N : ℕ} {x : Fin N → M} (hx : ∀ i, x i ∈ center M) :
      ψ N x ∈ (center M).map (j 0) := by
    rw [show ψ N x = _ from MonoidHom.noncommPiCoprod_apply _ _]
    exact noncommProd_mem _ _ fun i _ => ⟨x i, hx i, (hcopy (hx i) i).symm⟩
  have hsub : (center M).map (j 0) ≤ center G := by
    rintro _ ⟨z, hz, rfl⟩
    exact hZ hz
  have hcenter : center G = (center M).map (j 0) := by
    refine le_antisymm (fun g hg => ?_) hsub
    obtain ⟨N, x, rfl⟩ := hall g
    refine hprod fun i => mem_center_iff.2 fun y => ?_
    have h₁ : ψ N (Pi.mulSingle i y * x) = ψ N (x * Pi.mulSingle i y) := by
      rw [map_mul, map_mul, mem_center_iff.1 hg]
    have h₂ : ψ N (x⁻¹ * (Pi.mulSingle i y)⁻¹ * x * Pi.mulSingle i y) = 1 := by
      rw [mul_assoc, map_mul, ← h₁, ← map_mul]
      simp [mul_assoc]
    have h₃ : x⁻¹ * (Pi.mulSingle i y)⁻¹ * x * Pi.mulSingle i y =
        Pi.mulSingle i ((x i)⁻¹ * y⁻¹ * x i * y) := by
      funext k
      obtain rfl | hk := eq_or_ne k i
      · simp
      · simp [Pi.mulSingle_eq_of_ne hk]
    rw [h₃, hψ, map_eq_one_iff _ (hj i), mul_assoc, ← mul_inv_rev, inv_mul_eq_one] at h₂
    exact h₂
  refine ⟨?_, fun g => ?_, fun g h => ?_, ?_⟩
  · rw [hcenter, ← hc]
    exact (Nat.card_congr ((center M).equivMapOfInjective (j 0) (hj 0)).toEquiv).symm
  · obtain ⟨N, x, rfl⟩ := hall g
    rw [← map_pow]
    exact hsub (hprod fun i => hpow (x i))
  · obtain ⟨N₁, h₁⟩ := hall g
    obtain ⟨N₂, h₂⟩ := hall h
    obtain ⟨x, rfl⟩ := hmono (le_max_left N₁ N₂) h₁
    obtain ⟨y, rfl⟩ := hmono (le_max_right N₁ N₂) h₂
    rw [← map_commutatorElement]
    exact hsub (hprod fun i => hcomm (x i) (y i))
  · -- an element `a` commutes with almost all copies
    rintro ⟨a, ha⟩
    obtain ⟨N, x, rfl⟩ := hall a
    obtain ⟨y, hy⟩ := hx
    have h : Commute (j N y) (ψ N x) :=
      MonoidHom.commute_noncommPiCoprod _ (fun (i : Fin N) z => (hjk N i i.2.ne' y z).1) x
    refine hy (hj N ?_)
    rw [map_pow, map_one, ha, commutatorElement_eq_one_iff_mul_comm]
    exact h

/-- If `M` is countable, then the central product is countable. -/
theorem IsCentralProduct.countable [Countable M] (h : IsCentralProduct M G) : Countable G := by
  obtain ⟨j, -, hgen, -⟩ := h
  refine Function.Surjective.countable (f := fun l : List (ℕ × M) =>
    (l.map fun q => j q.1 q.2).prod) fun g => ?_
  have hg : g ∈ closure {g | ∃ i x, j i x = g} := hgen ▸ mem_top g
  induction hg using closure_induction with
  | mem g hg =>
    obtain ⟨i, x, rfl⟩ := hg
    exact ⟨[(i, x)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨l, rfl⟩ := hg
    obtain ⟨l', rfl⟩ := hh
    exact ⟨l ++ l', by simp⟩
  | inv g _ hg =>
    obtain ⟨l, rfl⟩ := hg
    exact ⟨(l.map fun q => (q.1, q.2⁻¹)).reverse, by
      simp [List.prod_inv_reverse, List.map_reverse, Function.comp_def]⟩

end CentralProduct

section Group

open Subgroup

attribute [-instance] groupStructure
attribute [local instance] TauCeti.Group.structureOfGroup

/-- The structure of the statement file is the one of TauCeti. -/
theorem groupStructure_eq (G : Type) [Group G] :
    groupStructure G = TauCeti.Group.structureOfGroup G := by
  ext n f x
  · cases f
    · exact (TauCeti.Group.funMap_one x).symm
    · exact (TauCeti.Group.funMap_inv x).symm
    · exact (TauCeti.Group.funMap_mul x).symm
  · exact f.elim

/-- The properties of the theory of a group in the class that is studied in the library. -/
theorem PowerNotInner.properties_completeTheory {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type}
    [Group G] (hG : PowerNotInner p G) :
    let T := Language.group.completeTheory G
    ¬ Pseudofinite T ∧ FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Supersimple T ∧
      SURankOne T ∧ OneBased T := by
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := hG.exists_axiom hp
  obtain ⟨h₅, -, h₆, h₇⟩ := hG.properties hp
  have hφ (N : Type) [Language.group.Structure N] :
      N ⊨ φ ↔ N ⊨ Language.group.completeTheory G := by
    have : Nonempty N := ⟨funMap TauCeti.Group.oneFunc ![]⟩
    rw [h₂]
    refine ⟨fun h => (Theory.model_iff _).2 fun ψ hψ => (h ψ).2 hψ, fun h ψ => ?_⟩
    exact (completeTheory.isComplete Language.group G).realize_sentence_iff ψ N |>.trans
      ((completeTheory.isComplete Language.group G).realize_sentence_iff ψ G).symm
  have hGφ : G ⊨ φ := (h₁ G).2 hG
  have := hG.infinite hp
  refine ⟨fun h => ?_, ⟨φ, fun N _ _ => hφ N⟩, ⟨⟨G, inferInstance, this, inferInstance⟩, ?_⟩,
    supersimple_iff.2 h₅, suRankOne_iff.2 fun N _ _ hN a C => (h₆ N hN a C).1,
    oneBased_iff.2 fun N _ _ => h₇ N⟩
  · obtain ⟨N, _, hfin, -, hN⟩ := h φ hGφ
    exact not_finite_iff_infinite.2 (h₃ N hN) hfin
  · exact fun N N' _ _ _ _ _ _ hN hN' => h₄ N N' ((hφ N).2 hN) ((hφ N').2 hN')

end Group

/-- The group `M(ω)` of Theorem 1.3 is unique up to isomorphism. -/
theorem IsCentralProduct.nonempty_mulEquiv {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {M : Type} [Group M]
    (hM : Nat.card M = p ^ 3) (hexp : Monoid.exponent M = p ^ 2) (hne : ∃ x y : M, x * y ≠ y * x)
    {G H : Type} [Group G] [Group H] (hG : IsCentralProduct M G) (hH : IsCentralProduct M H) :
    Nonempty (G ≃* H) := by
  obtain ⟨h₁, h₂, h₃⟩ := center_of_card_eq_cube hM hne
  have h₄ := (exponent_eq_sq_iff hM hne).1 hexp
  have : Finite M := Nat.finite_of_card_ne_zero (hM ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  have := hG.countable
  have := hH.countable
  exact (hG.powerNotInner h₁ h₂ h₃ h₄).nonempty_mulEquiv hp (hH.powerNotInner h₁ h₂ h₃ h₄)

theorem theory_of_group (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (M : Type) [Group M]
    (hM : Nat.card M = p ^ 3) (hexp : Monoid.exponent M = p ^ 2) (hne : ∃ x y : M, x * y ≠ y * x) :
    (∃ (G : Type) (_ : Group G), IsCentralProduct M G) ∧
    ∀ (G : Type) [Group G], IsCentralProduct M G →
      let T := Language.group.completeTheory G
      ¬ Pseudofinite T ∧ FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Supersimple T ∧
        SURankOne T ∧ OneBased T := by
  obtain ⟨h₁, h₂, h₃⟩ := center_of_card_eq_cube hM hne
  refine ⟨⟨_, _, isCentralProduct_centralPower⟩, fun G _ hG => ?_⟩
  have hG' := hG.powerNotInner h₁ h₂ h₃ ((exponent_eq_sq_iff hM hne).1 hexp)
  have := hG'.properties_completeTheory hp
  rwa [← groupStructure_eq] at this

end P0128
