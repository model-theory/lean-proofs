module

public import Formalized.Common.GaugedLogic.ExistentiallyClosed
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Substructures

/-!
# Unbounded continuous logic: countable existentially closed substructures

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

## Main results

* `GaugedLogic.exists_countable_isExistentiallyClosed`: if the language is countable, then every
  countable subset of a structure `M` is contained in a countable substructure that is existentially
  closed in `M`.
* `GaugedLogic.Emb.isExistentiallyClosed_of_forall_exists`: if every finite tuple in `M` is
  contained in a substructure of `M` that is existentially closed in the extension `N` of `M`, then
  `M` is existentially closed in `N`.

Together they reduce statements on existential closedness to countable structures.

## Implementation

The connectives of the logic are arbitrary continuous functions, so that there are uncountably many
formulas even if the language is countable. But existential closedness can be tested with finitely
many atomic formulas at a time (`GaugedLogic.Emb.isExistentiallyClosed_iff_forall_isAtomic`), with
rational approximations of the values, and there are only countably many conditions of this kind.
We add to the language function symbols for solutions of these conditions, and take a substructure
for this countable first-order language.
-/

@[expose] public section

open FirstOrder
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

variable {L : Language.{u, v}} {Δ : Moduli L}

/-- If every finite tuple in `M` is contained in a substructure of `M` that is existentially closed
in `N`, then `M` is existentially closed in `N`. -/
theorem Emb.isExistentiallyClosed_of_forall_exists {M : Type w} {N : Type w'} [Structure L M]
    [Structure L N] {f : Emb L M N}
    (h : ∀ (n : ℕ) (b : Fin n → M), ∃ (K : Type w'') (_ : Structure L K) (i : Emb L K M),
      (∀ j, b j ∈ Set.range i) ∧ (f.comp i).IsExistentiallyClosed) : f.IsExistentiallyClosed := by
  intro n m φ hφ b r ε hr hε ⟨a, ha, h0⟩
  obtain ⟨K, _, i, hi, hK⟩ := h n b
  choose c hc using hi
  obtain rfl : i ∘ c = b := funext hc
  obtain ⟨a', h1, h2⟩ := hK n m φ hφ c r ε hr hε ⟨a, ha, h0⟩
  refine ⟨i ∘ a', by rwa [tupleGauge_comp], ?_⟩
  rwa [← Sum.comp_elim, hφ.value_comp i]

/-- If a language is countable, then there are only countably many atomic formulas in countably many
variables. -/
theorem countable_isAtomic [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    (α : Type w) [Countable α] : Countable {φ : Formula L α // φ.IsAtomic} := by
  let F : (L.Term (α ⊕ Fin 0) × L.Term (α ⊕ Fin 0)) ⊕
      (Σ R : Σ k, L.Relations k, Fin R.1 → L.Term (α ⊕ Fin 0)) ⊕ L.Term (α ⊕ Fin 0) →
        {φ : Formula L α // φ.IsAtomic} := fun x => match x with
    | .inl (s, t) => ⟨BoundedFormula.eq s t, trivial⟩
    | .inr (.inl ⟨R, t⟩) => ⟨BoundedFormula.rel R.2 t, trivial⟩
    | .inr (.inr t) => ⟨BoundedFormula.ht t, trivial⟩
  refine Function.Surjective.countable (f := F) fun ⟨φ, hφ⟩ => ?_
  cases φ with
  | eq s t => exact ⟨.inl (s, t), rfl⟩
  | rel R t => exact ⟨.inr (.inl ⟨⟨_, R⟩, t⟩), rfl⟩
  | ht t => exact ⟨.inr (.inr t), rfl⟩
  | conn u φ => exact hφ.elim
  | sup f φ => exact hφ.elim

/-- If the language is countable, then every countable subset of a structure `M` is contained in a
countable substructure that is existentially closed in `M`. -/
theorem exists_countable_isExistentiallyClosed [Nonempty (L.Functions 0)]
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] (M : Str.{u, v, w} Δ)
    (A : Set M) (hA : A.Countable) :
    ∃ (K : Str.{u, v, w} Δ) (f : Emb L K M), Countable K ∧ A ⊆ Set.range f ∧
      f.IsExistentiallyClosed := by
  classical
  -- `good Ψ k b a` means that the formulas in `Ψ` have at `(b, a)` the prescribed values up to
  -- `1 / (k + 1)`
  let good {n m : ℕ} (Ψ : Finset ({φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} × ℚ)) (k : ℕ)
      (b : Fin n → M) (a : Fin m → M) : Prop :=
    ∀ p ∈ Ψ, |p.1.1.value (Sum.elim b a) - p.2| < 1 / (k + 1 : ℝ)
  let sol {n m : ℕ} (Ψ : Finset ({φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} × ℚ)) (k : ℕ)
      (b : Fin n → M) : Fin m → M :=
    if h : ∃ a, good Ψ k b a then h.choose else fun _ => Classical.arbitrary M
  have sol_spec {n m : ℕ} (Ψ : Finset ({φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} × ℚ)) (k : ℕ)
      (b : Fin n → M) (h : ∃ a, good Ψ k b a) : good Ψ k b (sol Ψ k b) := by
    simp only [sol, dite_eq_left h]
    exact h.choose_spec
  -- the language with symbols for the solutions
  let L' : Language.{max u v, 0} := ⟨fun n => L.Functions n ⊕ (Σ m : ℕ,
    (Finset ({φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} × ℚ) × ℕ) × Fin m), fun _ => Empty⟩
  let : L'.Structure M :=
    { funMap := fun f x => match f with
        | .inl f => funMap f x
        | .inr ⟨_, (Ψ, k), j⟩ => sol Ψ k x j
      RelMap := fun r => r.elim }
  have hL' : Countable (Σ n, L'.Functions n) := by
    have h1 (n : ℕ) : Countable (L.Functions n) :=
      Function.Injective.countable (sigma_mk_injective (i := n))
    have h2 (n m : ℕ) : Countable {φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} :=
      countable_isAtomic _
    exact inferInstanceAs (Countable (Σ n, L.Functions n ⊕ (Σ m : ℕ,
      (Finset ({φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} × ℚ) × ℕ) × Fin m)))
  let S : L'.Substructure M := Language.Substructure.closure L' A
  have hS : Countable S := hA.substructure_closure (L := L')
  let : Structure L S :=
    { funMap := fun f x => ⟨funMap f fun i => (x i).1, S.fun_mem (.inl f) _ fun i => (x i).2⟩
      relMap := fun R x => relMap R fun i => (x i).1
      gauge := fun x => gauge L x.1 }
  let f : Emb L S M :=
    { toFun := Subtype.val
      injective' := Subtype.val_injective
      map_funMap' := fun _ _ => rfl
      relMap_map' := fun _ _ => rfl
      gauge_map' := fun _ => rfl }
  refine ⟨⟨S, f.isGauged M.isGauged⟩, f, hS, fun x hx =>
    ⟨⟨x, Language.Substructure.subset_closure hx⟩, rfl⟩, ?_⟩
  refine (Emb.isExistentiallyClosed_iff_forall_isAtomic M.isGauged).2 fun n m Φ hΦ b a ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  choose q hq using fun φ : Formula L (Fin n ⊕ Fin m) =>
    exists_rat_near (φ.value (Sum.elim (f ∘ b) a)) (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  let Ψ : Finset ({φ : Formula L (Fin n ⊕ Fin m) // φ.IsAtomic} × ℚ) :=
    Φ.attach.image fun φ => (⟨φ.1, hΦ φ.1 φ.2⟩, q φ.1)
  have h1 : good Ψ k (f ∘ b) (sol Ψ k (f ∘ b)) := sol_spec Ψ k _ ⟨a, fun p hp => by
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hp
    exact hq φ.1⟩
  let a' : Fin m → S := fun j => ⟨sol Ψ k (f ∘ b) j,
    S.fun_mem (.inr ⟨m, (Ψ, k), j⟩) (f ∘ b) fun i => (b i).2⟩
  refine ⟨a', fun φ hφ => ?_⟩
  have h2 := h1 _ (Finset.mem_image_of_mem _ (Finset.mem_attach Φ ⟨φ, hφ⟩))
  have h3 : φ.value (Sum.elim b a') = φ.value (Sum.elim (f ∘ b) (sol Ψ k (f ∘ b))) := by
    rw [← (hΦ φ hφ).isQF.value_comp f, Sum.comp_elim]
    rfl
  rw [h3]
  have h4 := hq φ
  rw [abs_lt] at h2 h4
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

end GaugedLogic
