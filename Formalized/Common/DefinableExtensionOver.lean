module

public import Formalized.Common.DefinableExtension

/-!
# Extensions of definable structures, with parameters

Let `j : R → K` be an elementary embedding, and suppose that a structure `M` is definable in `R`
with parameters. We prove that `M` has an elementary extension that is definable in `K` over the
image of `R` by the same formulas (`ElementaryEmbedding.exists_definable_extension_over`). This is
the theorem `ElementaryEmbedding.exists_definable_extension` with parameters.

For the proof we name all elements of `R` by constants. Then definable without parameters in the new
language means definable over the set of the named elements
(`FirstOrder.Language.isDefinableSetOver_constants_iff`), and `j` is an elementary embedding for the
new language.

We also show that it is enough to consider the relations of a structure that are definable without
parameters, if we want to show that its relations are definable in another structure
(`FirstOrder.Language.isDefinableSetOver_image_of_forall`).
-/

@[expose] public section

open Set

universe u v u' v' w w' w''

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- If the elements `c a` of `N` are named by constants, then a set is definable without parameters
in the new language if and only if it is definable over the set of the elements `c a`. -/
theorem isDefinableSetOver_constants_iff {N : Type w} [L.Structure N] {R : Type w'} (c : R → N)
    {α : Type} [Finite α] {S : Set (α → N)} :
    (letI : (constantsOn R).Structure N := constantsOn.structure c
     (L[[R]]).IsDefinableSetOver (∅ : Set N) S) ↔ L.IsDefinableSetOver (range c) S := by
  let _ : (constantsOn R).Structure N := constantsOn.structure c
  have key (φ : (L[[R]]).Formula α) (x : α → N) :
      (show L.Formula (R ⊕ α) from BoundedFormula.constantsVarsEquiv φ).Realize (Sum.elim c x) ↔
        φ.Realize x :=
    BoundedFormula.realize_constantsVarsEquiv (M := N) (φ := φ) (v := x) (xs := default)
  rw [isDefinableSetOver_iff_definable, isDefinableSetOver_iff_definable, empty_definable_iff,
    definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨(show L.Formula (R ⊕ α) from BoundedFormula.constantsVarsEquiv φ).relabel
      (Sum.map (rangeFactorization c) id), Set.ext fun x => ?_⟩
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, ← key φ x]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  · rintro ⟨θ, rfl⟩
    refine ⟨BoundedFormula.constantsVarsEquiv.symm (θ.relabel (Sum.map (rangeSplitting c) id)),
      Set.ext fun x => ?_⟩
    rw [mem_ofPred_eq, mem_ofPred_eq, ← key]
    have h : (show L.Formula (R ⊕ α) from BoundedFormula.constantsVarsEquiv
        (BoundedFormula.constantsVarsEquiv.symm (θ.relabel (Sum.map (rangeSplitting c) id)))) =
          θ.relabel (Sum.map (rangeSplitting c) id) := _root_.Equiv.apply_symm_apply _ _
    rw [h, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i
    · exact (apply_rangeSplitting c i).symm
    · rfl

/-- Let `M` be a structure whose elements are represented by tuples from `K`, by means of an
injective map `inc`. If the images of the relations of `M` that are definable without parameters are
definable in `K`, then the images of the relations that are definable with parameters are definable
in `K`. -/
theorem isDefinableSetOver_image_of_forall {K : Type w} [L.Structure K] {L' : Language.{u', v'}}
    {M : Type w'} [L'.Structure M] {n : ℕ} {inc : M → Fin n → K} (hinc : Function.Injective inc)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
      L.IsDefinableSetOver (univ : Set K) {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) =
        inc (x i) l}) {k : ℕ} {S : Set (Fin k → M)} (hS : L'.IsDefinableSetOver (univ : Set M) S) :
    L.IsDefinableSetOver (univ : Set K) {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) =
      inc (x i) l} := by
  -- write `S` as a member of a family that is definable without parameters
  obtain ⟨s, c, F, -, hF, rfl⟩ := hS.exists_family
  have hT : L'.IsDefinableSetOver (∅ : Set M) {w : Fin (s + k) → M |
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)} := by
    change L'.DefinableOver _ fun w : Fin (s + k) → M =>
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)
    fun_prop
  -- substitute the tuples that represent the parameters
  have hg : L.DefinableOver (univ : Set K) fun (z : Fin k × Fin n → K) (q : Fin (s + k) × Fin n) =>
      Fin.addCases (motive := fun _ => K) (fun i => inc (c i) q.2) (fun i => z (i, q.2)) q.1 := by
    refine DefinableOver.pi ?_
    rintro ⟨i, l⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using DefinableOver.const ((L.dcl K).le_closure _ (mem_univ (inc (c i) l)))
    · simp only [Fin.addCases_right]
      fun_prop
  refine (congrArg (L.DefinableOver (univ : Set K)) (funext fun z => propext ?_)).mp
    (DefinableOver.comp (hdef (s + k) _ hT) hg)
  constructor
  · rintro ⟨w, hw, h⟩
    have h₁ : (fun i => w (Fin.castAdd k i)) = c := funext fun i => hinc (funext fun l => by
      simpa using (h (Fin.castAdd k i) l).symm)
    refine ⟨fun i => w (Fin.natAdd s i), h₁ ▸ hw, fun i l => ?_⟩
    simpa using h (Fin.natAdd s i) l
  · rintro ⟨x, hx, hz⟩
    refine ⟨Fin.append c x, by simpa using hx, fun i l => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simpa using hz i l

namespace ElementaryEmbedding

variable {R : Type w} {K : Type w''} [L.Structure R] [L.Structure K] (j : R ↪ₑ[L] K)

/-- An elementary embedding remains elementary if we name the elements of the smaller structure by
constants. -/
def nameConstants :
    letI : (constantsOn R).Structure R := constantsOn.structure id
    letI : (constantsOn R).Structure K := constantsOn.structure j
    R ↪ₑ[L[[R]]] K :=
  letI : (constantsOn R).Structure R := constantsOn.structure id
  letI : (constantsOn R).Structure K := constantsOn.structure j
  { toFun := j
    map_formula' := fun n φ x => by
      have h₁ := BoundedFormula.realize_constantsVarsEquiv (M := K) (φ := φ) (v := j ∘ x)
        (xs := default)
      have h₂ := BoundedFormula.realize_constantsVarsEquiv (M := R) (φ := φ) (v := x)
        (xs := default)
      refine h₁.symm.trans (Iff.trans ?_ h₂)
      refine Iff.trans (iff_of_eq (congrArg (fun v => BoundedFormula.Realize _ v _) ?_))
        (j.map_formula (BoundedFormula.constantsVarsEquiv φ) (Sum.elim id x))
      funext i
      rcases i with i | i <;> rfl }

variable {L' : Language.{u', v'}} [L'.IsRelational] {M : Type w'} [L'.Structure M] {n : ℕ}

/-- **Extensions of definable structures, with parameters.** Let `j : R → K` be an elementary
embedding, and let `M` be a structure for a language `L'` without function symbols. Suppose that `M`
is definable in `R` with parameters, by means of the injective map `inc₀` from `M` to the tuples
from `R`: the images of the relations on `M` that are definable without parameters are definable in
`R`. Then there is an elementary extension `M₁` of `M` that is definable in `K` over the image
of `R`, by means of a map `inc` that extends `inc₀`. -/
theorem exists_definable_extension_over (inc₀ : M → Fin n → R) (h₀ : Function.Injective inc₀)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
      L.IsDefinableSetOver (univ : Set R) {z : Fin k × Fin n → R | ∃ x ∈ S, ∀ i l, z (i, l) =
        inc₀ (x i) l}) :
    ∃ (M₁ : Type w'') (_ : L'.Structure M₁) (jM : M ↪ₑ[L'] M₁) (inc : M₁ → Fin n → K),
      Function.Injective inc ∧ (∀ x i, inc (jM x) i = j (inc₀ x i)) ∧
      ∀ (k : ℕ) (S : Set (Fin k → M₁)), L'.IsDefinableSetOver (∅ : Set M₁) S →
        L.IsDefinableSetOver (Set.range j) {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) =
          inc (x i) l} := by
  let _ : (constantsOn R).Structure R := constantsOn.structure id
  let _ : (constantsOn R).Structure K := constantsOn.structure j
  obtain ⟨M₁, _, jM, inc, h₁, h₂, -, h₃⟩ := j.nameConstants.exists_definable_extension inc₀ h₀
    fun k S hS => (isDefinableSetOver_constants_iff (id : R → R)).2 (range_id ▸ hdef k S hS)
  exact ⟨M₁, _, jM, inc, h₁, h₂, fun k S hS => (isDefinableSetOver_constants_iff j).1 (h₃ k S hS)⟩

end ElementaryEmbedding

end FirstOrder.Language
