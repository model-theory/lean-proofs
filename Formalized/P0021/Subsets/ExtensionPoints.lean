module

public import Formalized.Common.DefinableExtensionOver
public import Formalized.Common.Trichotomy.Defs

/-!
# Extensions of definable structures and their points

Let `j : R → K` be an elementary embedding, and suppose that a structure `M` is definable in `R`
with parameters, by means of an injective map `inc₀` from `M` to the tuples from `R`. By
`ElementaryEmbedding.exists_definable_extension_over` the formulas that define `M` in `R` define an
elementary extension `M₁` of `M` in `K`. Here we add that the points of `M₁` that come from `R` are
the points of `M` (`P0021.exists_definable_extension_points`).

Such a map `inc₀` exists if `M` is interpreted in `R` and every element of `M` is represented by
only one tuple from `R` (`P0021.exists_inc_of_injOn`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v u' v' w w' w''

namespace P0021

variable {L : Language.{u, v}} {R : Type w} {K : Type w''} [L.Structure R] [L.Structure K]

/-- **Extensions of definable structures, with parameters, and their points.** This is
`ElementaryEmbedding.exists_definable_extension_over` with the additional statement that every point
of the image of `inc` that comes from `R` is a point of the image of `inc₀`. -/
theorem exists_definable_extension_points (j : R ↪ₑ[L] K) {L' : Language.{u', v'}}
    [L'.IsRelational] {M : Type w'} [L'.Structure M] {n : ℕ} (inc₀ : M → Fin n → R)
    (h₀ : Function.Injective inc₀)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
      L.IsDefinableSetOver (univ : Set R) {z : Fin k × Fin n → R | ∃ x ∈ S, ∀ i l, z (i, l) =
        inc₀ (x i) l}) :
    ∃ (M₁ : Type w'') (_ : L'.Structure M₁) (jM : M ↪ₑ[L'] M₁) (inc : M₁ → Fin n → K),
      Function.Injective inc ∧ (∀ x i, inc (jM x) i = j (inc₀ x i)) ∧
      (∀ y : Fin n → R, (fun i => j (y i)) ∈ range inc → ∃ x, inc₀ x = y) ∧
      ∀ (k : ℕ) (S : Set (Fin k → M₁)), L'.IsDefinableSetOver (∅ : Set M₁) S →
        L.IsDefinableSetOver (range j) {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) =
          inc (x i) l} := by
  let _ : (constantsOn R).Structure R := constantsOn.structure id
  let _ : (constantsOn R).Structure K := constantsOn.structure j
  obtain ⟨M₁, _, jM, inc, h₁, h₂, h₃, h₄⟩ := j.nameConstants.exists_definable_extension inc₀ h₀
    fun k S hS => (isDefinableSetOver_constants_iff (id : R → R)).2 (range_id ▸ hdef k S hS)
  exact ⟨M₁, _, jM, inc, h₁, h₂, h₃,
    fun k S hS => (isDefinableSetOver_constants_iff j).1 (h₄ k S hS)⟩

/-- If `M` is interpreted in `R` such that every element of `M` is represented by only one tuple,
then these tuples are the values of an injective map from `M` to the tuples from `R`, and the images
of the relations that are definable in `M` are definable in `R`. -/
theorem exists_inc_of_injOn {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]
    (J : Trichotomy.InducedReduct L R L' M) (hJ : InjOn J.proj J.carrier) :
    ∃ inc₀ : M → Fin J.n → R, Function.Injective inc₀ ∧
      ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (univ : Set M) S →
        L.IsDefinableSetOver (univ : Set R)
          {z : Fin k × Fin J.n → R | ∃ x ∈ S, ∀ i l, z (i, l) = inc₀ (x i) l} := by
  choose inc₀ h₀ h₀' using fun x : M => J.surjOn (mem_univ x)
  refine ⟨inc₀, fun x y h => by rw [← h₀' x, h, h₀' y], fun k S hS => ?_⟩
  refine (congrArg (L.DefinableOver _) (funext fun z => propext ?_)).mp
    (isDefinableSetOver_iff_definable.2 (J.definable k S (isDefinableSetOver_iff_definable.1 hS)))
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₂, fun i l => congrFun (hJ (h₁ i) (h₀ _) (h₀' _).symm) l⟩
  · rintro ⟨x, hx, hz⟩
    have h₁ (i) : (fun l => z (i, l)) = inc₀ (x i) := funext (hz i)
    refine ⟨fun i => by rw [h₁]; exact h₀ _, ?_⟩
    exact (congrArg (· ∈ S) (funext fun i => by rw [h₁, h₀'])).mpr hx

end P0021
