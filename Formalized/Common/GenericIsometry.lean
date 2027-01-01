module

public import Formalized.Common.InterpGroupOver
public import Formalized.Common.SortOverMap
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Logic.Small.Basic
import Mathlib.Algebra.Group.TransferInstance

/-!
# The group of the generic isometries of a strongly minimal sort

Let `Y` be a strongly minimal sort of a structure `U`, and let `δ` be a function on the pairs of
elements of `Y`, with values in any set, such that the relation `δ(x, y) = δ(x', y')` is definable
over `A`. We think of `δ(x, y)` as the distance or the difference of `x` and `y`. Write `∀* y` for
"for all but finitely many `y`". Suppose that

* for almost all pairs `(x, y)` the element `y` is determined by `x` and `δ(x, y)` up to a bounded
  finite number of possibilities: there is a number `m₀` with
  `∀* x, ∀* y, ∀ x', |{y' | δ(x', y') = δ(x, y)}| ≤ m₀`;
* almost all elements are determined by their distances:
  `∀* y, ∀ y' ≠ y, ¬ ∀* x, δ(x, y) = δ(x, y')`;
* `δ(x, y)` determines `δ(y, x)`.

(`FiniteInvariant`.) A *generic isometry* is a definable function `τ : Y → Y` such that
`∀* x, ∀* y, δ(τ x, τ y) = δ(x, y)`. The theorem `FiniteInvariant.exists_interpGroup` says that the
generic isometries modulo equality at almost all points form a group that is interpretable in `U`
over the same set `A` of parameters, together with its action on `Y`.

## The proof

A generic isometry has finite fibres, and it is injective outside of a finite set; so it has an
inverse up to finitely many points. The main point is that a generic isometry `τ` is determined by
two of its values: there are `y₁` and `y₂` such that for almost all `y` the element `τ y` is the
only `y'` with `δ(τ y₁, y') = δ(y₁, y)` and `δ(τ y₂, y') = δ(y₂, y)`. So the generic isometries are
represented by the quadruples `(y₁, τ y₁, y₂, τ y₂)`. Since the quantifier `∀*` is definable in a
strongly minimal sort, the set of these quadruples, equality at almost all points, and composition
are definable.

This is a direct construction of a group from a single invariant of pairs. It is used here instead
of the theorem on the group configuration (see A. Pillay, *Geometric stability theory*, Oxford Logic
Guides 32, Oxford University Press, 1996, chapter 5).
-/

@[expose] public section

open Set Filter

universe u v w w' x

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A B : Set U} {Y : Type w'}

/-- A function `δ` on the pairs of elements of the sort `Y` such that `δ(x, y) = δ(x', y')` is a
definable relation over `A`, almost all pairs `(x, y)` are determined by `x` and `δ(x, y)` up to
finitely many possibilities, almost all elements are determined by the values of `δ` at pairs with
almost all other elements, and `δ(y, x)` is determined by `δ(x, y)`. -/
structure FiniteInvariant (π : SortOver L A Y) (Δ : Type*) where
  /-- The invariant of a pair. -/
  δ : Y → Y → Δ
  /-- It is definable over `A` whether two pairs have the same invariant. -/
  definable : letI := π.plotSpace
    L.DefinableOver A fun p : (Y × Y) × (Y × Y) => δ p.1.1 p.1.2 = δ p.2.1 p.2.2
  /-- The number of the possibilities in the next condition. -/
  m₀ : ℕ
  /-- For almost all `x` and almost all `y`, for all `x'` there are at most `m₀` elements `y'` such
  that `(x', y')` has the same invariant as `(x, y)`. -/
  finite_fibres : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, ∀ x', {y' | δ x' y' = δ x y}.encard ≤ m₀
  /-- For almost all `y` and all `y' ≠ y`, there are infinitely many `x` with
  `δ(x, y) ≠ δ(x, y')`. -/
  separates : ∀ᶠ y in cofinite, ∀ y', y' ≠ y → ¬ ∀ᶠ x in cofinite, δ x y = δ x y'
  /-- The invariant of `(x, y)` determines the invariant of `(y, x)`. -/
  symm : ∀ x y x' y', δ x y = δ x' y' → δ y x = δ y' x'

namespace FiniteInvariant

variable {π : SortOver L A Y} {Δ : Type*} (I : FiniteInvariant π Δ) {τ σ : Y → Y}

/-- A generic isometry: a function `τ : Y → Y` that is definable with parameters and preserves the
invariant of almost all pairs. -/
def IsIso (τ : Y → Y) : Prop :=
  (letI := π.plotSpace; L.DefinableOver (univ : Set U) τ) ∧
    ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, I.δ (τ x) (τ y) = I.δ x y

/-! ### Definability -/

/-- If four elements of the sort depend definably on `x`, then it is a definable condition on `x`
that the invariants of two pairs are equal. -/
theorem definableOver_δ_eq {X : Type*} [PlotSpace L U X] (h : A ⊆ B) {f g f' g' : X → Y}
    (hf : letI := π.plotSpace; L.DefinableOver B f) (hg : letI := π.plotSpace; L.DefinableOver B g)
    (hf' : letI := π.plotSpace; L.DefinableOver B f')
    (hg' : letI := π.plotSpace; L.DefinableOver B g') :
    L.DefinableOver B fun x => I.δ (f x) (g x) = I.δ (f' x) (g' x) := by
  let _ := π.plotSpace
  exact (I.definable.mono h).comp ((hf.prodMk hg).prodMk (hf'.prodMk hg'))

variable {I}

/-! ### Generic isometries -/

/-- For a generic isometry the two quantifiers can be exchanged. -/
theorem IsIso.swap (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, I.δ (τ x) (τ y) = I.δ x y := by
  let _ := π.plotSpace
  have hd := hτ.1
  refine (hY.eventually_swap hY ?_).1 hτ.2
  exact I.definableOver_δ_eq (subset_univ A) (hd.comp DefinableOver.fst)
    (hd.comp DefinableOver.snd) DefinableOver.fst DefinableOver.snd

/-- The fibres of a generic isometry are finite. -/
theorem IsIso.tendsto (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    Tendsto τ cofinite cofinite := by
  let _ := π.plotSpace
  have _ : Infinite Y := hY.1
  have hd := hτ.1
  refine Tendsto.cofinite_of_finite_preimage_singleton fun w => ?_
  have hw : L.DefinableOver (univ : Set U) fun y => τ y = w :=
    π.definableOver_eq hd (π.definableOver_const w)
  rcases hY.eventually_or hw with h | h
  · -- if `τ` is constant at almost all points, then almost all pairs have the same invariant
    exfalso
    have h₁ : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, I.δ w w = I.δ x y := by
      filter_upwards [hτ.2, h] with x hx hxw
      filter_upwards [hx, h] with y hy hyw
      rwa [hxw, hyw] at hy
    obtain ⟨x, hx, hx'⟩ := (h₁.and I.finite_fibres).exists
    obtain ⟨y, hy, hy'⟩ := (hx.and hx').exists
    have h₂ : {y' | I.δ x y' = I.δ x y}.Finite := finite_of_encard_le_coe (hy' x)
    have h₃ : ∀ᶠ y' in cofinite, I.δ x y' = I.δ x y := hx.mono fun y' h' => h'.symm.trans hy
    exact Set.infinite_univ ((h₂.union h₃).subset fun y' _ => em _)
  · have h' : {y | τ y = w}.Finite := by
      simpa using (h : {y | ¬ ¬ τ y = w}.Finite)
    exact h'.to_subtype

/-- A property holds for almost all elements if and only if it holds for the images of almost all
elements under a generic isometry. -/
theorem IsIso.map_cofinite (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    Filter.map τ cofinite = cofinite := by
  let _ := π.plotSpace
  have _ : Infinite Y := hY.1
  refine le_antisymm (hτ.tendsto hY) fun s hs => ?_
  have hr : L.DefinableOver (univ : Set U) fun w => ∃ y, τ y = w :=
    π.definableOver_exists (subset_univ A)
      (π.definableOver_eq (hτ.1.comp DefinableOver.snd) DefinableOver.fst)
  have h₁ : ∀ᶠ w in cofinite, ∃ y, τ y = w := by
    refine (hY.eventually_or hr).resolve_right fun h => ?_
    obtain ⟨y, hy⟩ := ((hτ.tendsto hY).eventually h).exists
    exact hy ⟨y, rfl⟩
  have h₂ : {y | ¬ τ y ∈ s}.Finite := hs
  refine (h₁.union (h₂.image τ)).subset fun w hw => ?_
  by_cases h : ∃ y, τ y = w
  · obtain ⟨y, rfl⟩ := h
    exact .inr ⟨y, hw, rfl⟩
  · exact .inl h

/-- A property holds for almost all elements if and only if it holds for the images of almost all
elements under a generic isometry. -/
theorem IsIso.eventually_comp (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) {P : Y → Prop} :
    (∀ᶠ y in cofinite, P (τ y)) ↔ ∀ᶠ w in cofinite, P w := by
  rw [← eventually_map (P := P), hτ.map_cofinite hY]

/-- The identity is a generic isometry. -/
theorem IsIso.id : I.IsIso fun y => y :=
  ⟨by let _ := π.plotSpace; exact DefinableOver.id, .of_forall fun _ => .of_forall fun _ => rfl⟩

/-- The composition of two generic isometries is a generic isometry. -/
theorem IsIso.comp (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) (hσ : I.IsIso σ) :
    I.IsIso fun y => τ (σ y) := by
  let _ := π.plotSpace
  refine ⟨hτ.1.comp hσ.1, ?_⟩
  filter_upwards [(hσ.eventually_comp hY).2 hτ.2, hσ.2] with x hx hx'
  filter_upwards [(hσ.eventually_comp hY).2 hx, hx'] with y hy hy'
  exact hy.trans hy'

/-- A definable function that is equal to a generic isometry at almost all points is a generic
isometry. -/
theorem IsIso.congr (hτ : I.IsIso τ) (hσ : letI := π.plotSpace; L.DefinableOver (univ : Set U) σ)
    (h : ∀ᶠ y in cofinite, σ y = τ y) : I.IsIso σ := by
  refine ⟨hσ, ?_⟩
  filter_upwards [hτ.2, h] with x hx hx'
  filter_upwards [hx, h] with y hy hy'
  rwa [hx', hy']

/-- For almost all `y` the value `τ y` is determined by its distances from almost all elements. -/
theorem IsIso.separates (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∀ᶠ y in cofinite, ∀ y', (∀ᶠ x in cofinite, I.δ x (τ y) = I.δ x y') → y' = τ y := by
  filter_upwards [(hτ.eventually_comp hY).2 I.separates] with y hy y' h
  exact by_contra fun h' => hy y' h' h

/-- For almost all `y`, a generic isometry `τ` takes the value `τ y` only at the point `y`. -/
theorem IsIso.eventually_injective (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∀ᶠ y in cofinite, ∀ y', τ y' = τ y → y' = y := by
  -- `E` is the finite set of the points at which `τ` does not preserve the distances
  let E := {y | ¬ ∀ᶠ x in cofinite, I.δ (τ x) (τ y) = I.δ x y}
  have hE : E.Finite := hτ.swap hY
  have h₁ : ∀ᶠ y in cofinite, τ y ∉ τ '' E :=
    (hτ.eventually_comp hY).2 ((hE.image τ).subset fun w hw => not_not.1 hw)
  filter_upwards [hτ.swap hY, I.separates, h₁] with y hy hy' hyE y' h
  by_contra hne
  have h₂ : ∀ᶠ x in cofinite, I.δ (τ x) (τ y') = I.δ x y' :=
    by_contra fun h₂ => hyE ⟨y', h₂, h⟩
  refine hy' y' hne ?_
  filter_upwards [hy, h₂] with x hx hx'
  rw [← hx, ← hx', h]

/-- Every generic isometry has an inverse up to finitely many points. -/
theorem IsIso.exists_inverse (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∃ σ, I.IsIso σ ∧ (∀ᶠ y in cofinite, σ (τ y) = y) ∧ ∀ᶠ y in cofinite, τ (σ y) = y := by
  let _ := π.plotSpace
  let σ : Y → Y := fun w => SortOver.uniqueOr (fun y => τ y = w) w
  have hσ : L.DefinableOver (univ : Set U) σ := π.definableOver_uniqueOr (subset_univ A)
    (π.definableOver_eq (hτ.1.comp DefinableOver.snd) DefinableOver.fst) DefinableOver.id
  have h₁ : ∀ᶠ y in cofinite, σ (τ y) = y :=
    (hτ.eventually_injective hY).mono fun y hy => SortOver.uniqueOr_eq rfl hy
  refine ⟨σ, ⟨hσ, ?_⟩, h₁, (hτ.eventually_comp hY).1 (h₁.mono fun y hy => by rw [hy])⟩
  refine (hτ.eventually_comp hY).1 ?_
  filter_upwards [hτ.2, h₁] with x hx hx'
  refine (hτ.eventually_comp hY).1 ?_
  filter_upwards [hx, h₁] with y hy hy'
  rw [hx', hy', hy]

/-! ### The group of the generic isometries modulo equality at almost all points -/

variable (I)

/-- Two generic isometries are equivalent if they are equal at almost all points. -/
def isoSetoid : Setoid {τ : Y → Y // I.IsIso τ} where
  r τ σ := ∀ᶠ y in cofinite, τ.1 y = σ.1 y
  iseqv := ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ h => h.symm,
    fun h h' => (h.and h').mono fun _ h => h.1.trans h.2⟩

/-- The generic isometries modulo equality at almost all points form a group. -/
@[reducible] noncomputable def isoGroup (hY : π.IsStronglyMinimal) : Group (Quotient I.isoSetoid) :=
  letI : Mul (Quotient I.isoSetoid) := ⟨Quotient.map₂
    (fun τ σ => ⟨fun y => τ.1 (σ.1 y), τ.2.comp hY σ.2⟩) fun τ τ' h σ σ' h' => by
      change ∀ᶠ y in cofinite, τ.1 (σ.1 y) = τ'.1 (σ'.1 y)
      filter_upwards [(σ.2.eventually_comp hY).2 h, h'] with y hy hy'
      rw [hy, hy']⟩
  letI : One (Quotient I.isoSetoid) := ⟨⟦⟨fun y => y, IsIso.id⟩⟧⟩
  letI : Inv (Quotient I.isoSetoid) := ⟨fun q => ⟦⟨_, (q.out.2.exists_inverse hY).choose_spec.1⟩⟧⟩
  Group.ofLeftAxioms
    (by
      rintro ⟨τ⟩ ⟨σ⟩ ⟨ρ⟩
      rfl)
    (by
      rintro ⟨τ⟩
      rfl)
    (by
      intro q
      refine (congrArg (q⁻¹ * ·) q.out_eq.symm).trans (Quotient.sound ?_)
      exact (q.out.2.exists_inverse hY).choose_spec.2.1)

/-- There is a group `G` with a map `cl` that sends every generic isometry to its class modulo
equality at almost all points. The elements of `G` are in the universe of the structure. -/
theorem exists_group (hY : π.IsStronglyMinimal) :
    ∃ (G : Type w) (_ : Group G) (cl : (Y → Y) → G),
      (∀ g, ∃ τ, I.IsIso τ ∧ cl τ = g) ∧
      (∀ τ σ, I.IsIso τ → I.IsIso σ → (cl τ = cl σ ↔ ∀ᶠ y in cofinite, τ y = σ y)) ∧
      ∀ τ σ, I.IsIso τ → I.IsIso σ → cl (fun y => τ (σ y)) = cl τ * cl σ := by
  classical
  have _ : Small.{w} Y := small_of_surjective π.surjective
  have _ : Small.{w} (Quotient I.isoSetoid) := small_of_surjective Quotient.mk_surjective
  let _ := I.isoGroup hY
  let e := (equivShrink.{w} (Quotient I.isoSetoid)).symm
  let _ : Group (Shrink.{w} (Quotient I.isoSetoid)) := e.group
  let c : (Y → Y) → Quotient I.isoSetoid := fun τ => if h : I.IsIso τ then ⟦⟨τ, h⟩⟧ else 1
  have hc : ∀ τ (h : I.IsIso τ), c τ = ⟦⟨τ, h⟩⟧ := fun τ h => dite_eq_left h
  refine ⟨Shrink.{w} (Quotient I.isoSetoid), inferInstance, fun τ => e.symm (c τ), fun g => ?_,
    fun τ σ hτ hσ => ?_, fun τ σ hτ hσ => ?_⟩
  · obtain ⟨⟨τ, hτ⟩, h⟩ := Quotient.mk_surjective (e g)
    exact ⟨τ, hτ, (congrArg e.symm ((hc τ hτ).trans h)).trans (e.symm_apply_apply g)⟩
  · rw [e.symm.injective.eq_iff, hc τ hτ, hc σ hσ, Quotient.eq]
    rfl
  · change e.symm (c fun y => τ (σ y)) = e.symm (e (e.symm (c τ)) * e (e.symm (c σ)))
    rw [e.apply_symm_apply, e.apply_symm_apply, hc τ hτ, hc σ hσ, hc _ (hτ.comp hY hσ)]
    rfl

/-! ### Codes for generic isometries -/

/-- The function with the code `c`. Its value at `y` is the only `y'` that has the same distance
from `c 1` as `y` from `c 0`, and the same distance from `c 3` as `y` from `c 2`. If there is no
such element or more than one, the value is `y`. -/
noncomputable def ofCode (c : Fin 4 → Y) (y : Y) : Y :=
  SortOver.uniqueOr (fun y' => I.δ (c 1) y' = I.δ (c 0) y ∧ I.δ (c 3) y' = I.δ (c 2) y) y

/-- The function with the code `c` depends definably on `c`. -/
theorem definableOver_ofCode : letI := π.plotSpace
    L.DefinableOver A fun p : (Fin 4 → Y) × Y => I.ofCode p.1 p.2 := by
  let _ := π.plotSpace
  refine π.definableOver_uniqueOr subset_rfl (DefinableOver.and ?_ ?_) DefinableOver.snd
  · exact I.definableOver_δ_eq subset_rfl (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact I.definableOver_δ_eq subset_rfl (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The function with the code `c` is definable with parameters. -/
theorem definableOver_ofCode_const (c : Fin 4 → Y) :
    letI := π.plotSpace; L.DefinableOver (univ : Set U) (I.ofCode c) := by
  let _ := π.plotSpace
  exact (I.definableOver_ofCode.mono (subset_univ A)).comp
    ((DefinableOver.pi fun i => π.definableOver_const (c i)).prodMk DefinableOver.id)

variable {I}

/-- Every generic isometry is determined by two of its values, up to equality at almost all points:
it has a code. -/
theorem IsIso.exists_code (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∃ c, ∀ᶠ y in cofinite, I.ofCode c y = τ y := by
  let _ := π.plotSpace
  have _ : Infinite Y := hY.1
  have hd := hτ.1
  obtain ⟨y₁, h₁, h₁'⟩ := (hτ.2.and I.finite_fibres).exists
  -- `y'` is a candidate for the value at `y` if it has the correct distance from `τ y₁`; almost all
  -- `w` distinguish the correct value from the other candidates
  let P : Y → Y → Prop := fun y w => I.δ (τ w) (τ y) = I.δ w y ∧
    ∀ y', I.δ (τ y₁) y' = I.δ y₁ y → I.δ (τ w) y' = I.δ w y → y' = τ y
  have hP : L.DefinableOver (univ : Set U) fun p : Y × Y => P p.1 p.2 := by
    refine DefinableOver.and ?_ (π.definableOver_forall (subset_univ A) (DefinableOver.imp ?_
      (DefinableOver.imp ?_ ?_)))
    · exact I.definableOver_δ_eq (subset_univ A) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)
    · exact I.definableOver_δ_eq (subset_univ A) (π.definableOver_const _) (by fun_prop)
        (π.definableOver_const _) (by fun_prop)
    · exact I.definableOver_δ_eq (subset_univ A) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)
    · exact π.definableOver_eq (by fun_prop) (by fun_prop)
  have h₂ : ∀ᶠ y in cofinite, ∀ᶠ w in cofinite, P y w := by
    filter_upwards [hτ.swap hY, hτ.separates hY, h₁'] with y hy hy' hy''
    refine hy.and ?_
    have hf : {y' | I.δ (τ y₁) y' = I.δ y₁ y}.Finite := finite_of_encard_le_coe (hy'' _)
    refine (eventually_all_finite hf).2 fun y' _ => ?_
    by_cases h : y' = τ y
    · exact .of_forall fun _ _ => h
    · have h₃ : ¬ ∀ᶠ x in cofinite, I.δ x (τ y) = I.δ x y' := fun h' => h (hy' y' h')
      have h₄ := hY.eventually_not (I.definableOver_δ_eq (subset_univ A) DefinableOver.id
        (π.definableOver_const _) DefinableOver.id (π.definableOver_const _)) h₃
      filter_upwards [hy, (hτ.eventually_comp hY).2 h₄] with w hw hw' hw''
      exact (hw' (hw.trans hw''.symm)).elim
  obtain ⟨y₂, h₃⟩ := ((hY.eventually_swap hY hP).1 h₂).exists
  refine ⟨![y₁, τ y₁, y₂, τ y₂], ?_⟩
  filter_upwards [h₁, h₃] with y hy hy'
  exact SortOver.uniqueOr_eq ⟨hy, hy'.1⟩ fun y' h => hy'.2 y' h.1 h.2

/-! ### The action on the sort -/

variable (I)

/-- The relation that holds for almost all `x` and `x' = τ x`: the element `x'` has the same
distance from `τ y` as `x` from `y`, for almost all `y`. -/
def Rel (τ : Y → Y) (x x' : Y) : Prop := ∀ᶠ y in cofinite, I.δ x' (τ y) = I.δ x y

/-- A function that depends only on the class of `τ` and is equal to `τ` at almost all points, if
`τ` is a generic isometry. -/
noncomputable def canonical (τ : Y → Y) (x : Y) : Y := SortOver.uniqueOr (I.Rel τ x) x

variable {I}

/-- The relation `Rel τ` depends only on the class of `τ`. -/
theorem rel_congr (h : ∀ᶠ y in cofinite, τ y = σ y) : I.Rel τ = I.Rel σ := by
  ext x x'
  exact eventually_congr (h.mono fun y hy => by rw [hy])

/-- For a generic isometry `τ` and almost all `x`, the element `τ x` is the only one that is related
to `x` by `Rel τ`. -/
theorem IsIso.eq_of_rel (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∀ᶠ x in cofinite, ∀ x', I.Rel τ x x' → x' = τ x := by
  filter_upwards [hτ.2, hτ.separates hY] with x hx hx' x' h
  refine hx' x' ((hτ.eventually_comp hY).1 ?_)
  filter_upwards [hx, h] with y hy hy'
  exact I.symm _ _ _ _ (hy.trans hy'.symm)

/-- A generic isometry `τ` is equal to `canonical τ` at almost all points. -/
theorem IsIso.canonical_eq (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∀ᶠ x in cofinite, I.canonical τ x = τ x := by
  filter_upwards [hτ.2, hτ.eq_of_rel hY] with x hx hx'
  exact SortOver.uniqueOr_eq hx hx'

/-- If `τ` is a generic isometry, then so is `canonical τ`. -/
theorem IsIso.isIso_canonical (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    I.IsIso (I.canonical τ) := by
  let _ := π.plotSpace
  have hd := hτ.1
  refine hτ.congr (π.definableOver_uniqueOr (subset_univ A) ?_ DefinableOver.id)
    (hτ.canonical_eq hY)
  exact hY.definableOver_eventually (subset_univ A) (I.definableOver_δ_eq (subset_univ A)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

variable (I)

/-- For almost all `x` and every function `τ`, at most `m₀` elements are related to `x` by
`Rel τ`. -/
theorem encard_rel_le (hY : π.IsStronglyMinimal) :
    ∀ᶠ x in cofinite, ∀ τ, {x' | I.Rel τ x x'}.encard ≤ I.m₀ := by
  let _ := π.plotSpace
  have _ : Infinite Y := hY.1
  have hd : L.DefinableOver (univ : Set U) fun p : Y × Y =>
      ∀ z, {y' | I.δ z y' = I.δ p.1 p.2}.encard ≤ I.m₀ := by
    refine π.definableOver_forall (subset_univ A)
      (π.definableOver_encard_le (subset_univ A) ?_ I.m₀)
    exact I.definableOver_δ_eq (subset_univ A) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  filter_upwards [(hY.eventually_swap hY hd).1 I.finite_fibres] with x hx τ
  by_contra h
  obtain ⟨x', hne, hx'⟩ := Set.encard_gt_iff_exists_fin.1 h
  obtain ⟨y, hy, hy'⟩ := (hx.and (eventually_all.2 hx')).exists
  exact Set.encard_gt_iff_exists_fin.2 ⟨x', hne, fun i => I.symm _ _ _ _ (hy' i)⟩ (hy (τ y))

/-- For almost all `x` and every `x'` there are at most `m₀` classes of generic isometries `τ` such
that `x` and `x'` are related by `Rel τ`. -/
theorem exists_not_rel (hY : π.IsStronglyMinimal) :
    ∀ᶠ x in cofinite, ∀ x' (τ : Fin (I.m₀ + 1) → Y → Y), (∀ i, I.IsIso (τ i)) →
      (∀ i j, i ≠ j → ¬ ∀ᶠ y in cofinite, τ i y = τ j y) → ¬ ∀ i, I.Rel (τ i) x x' := by
  let _ := π.plotSpace
  have _ : Infinite Y := hY.1
  filter_upwards [I.finite_fibres] with x hx x' τ hτ hne h
  have h₁ : ∀ᶠ y in cofinite, ∀ i j, i ≠ j → τ i y ≠ τ j y :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun _ h => (h hij).elim
      · exact (hY.eventually_not (π.definableOver_eq (hτ i).1 (hτ j).1) (hne i j hij)).mono
          fun _ h _ => h
  obtain ⟨y, hy, hy', hy''⟩ := (hx.and (h₁.and (eventually_all.2 h))).exists
  exact Set.encard_gt_iff_exists_fin.2 ⟨fun i => τ i y, hy', hy''⟩ (hy x')

/-! ### The interpretation of the group -/

/-- The function that is given by a tuple of elements of the structure. The tuple represents four
elements of the sort, which are the code of the function. -/
noncomputable def ofTuple (u : Fin (4 * π.n) → U) : Y → Y :=
  I.ofCode fun i => π.proj fun j => u (finProdFinEquiv (i, j))

variable {I} in
/-- Every generic isometry is given by a tuple, up to equality at almost all points. -/
theorem IsIso.exists_tuple (hY : π.IsStronglyMinimal) (hτ : I.IsIso τ) :
    ∃ u, I.IsIso (I.ofTuple u) ∧ ∀ᶠ y in cofinite, I.ofTuple u y = τ y := by
  let _ := π.plotSpace
  obtain ⟨c, hc⟩ := hτ.exists_code hY
  choose u hu using fun i => π.surjective (c i)
  have h : I.ofTuple (fun k => u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      I.ofCode c := by
    simp [ofTuple, hu]
  exact ⟨_, h ▸ hτ.congr (I.definableOver_ofCode_const c) hc, h ▸ hc⟩

/-- The function that is given by a tuple `u` depends definably on `u`. -/
theorem definableOver_ofTuple {X : Type*} [PlotSpace L U X] {u : X → Fin (4 * π.n) → U} {y : X → Y}
    (hu : L.DefinableOver A u) (hy : letI := π.plotSpace; L.DefinableOver A y) :
    letI := π.plotSpace; L.DefinableOver A fun x => I.ofTuple (u x) (y x) := by
  let _ := π.plotSpace
  exact I.definableOver_ofCode.comp ((DefinableOver.pi fun i =>
    (π.definableOver_proj subset_rfl).comp (by fun_prop)).prodMk hy)

/-- It is definable whether a tuple gives a generic isometry. -/
theorem definableOver_isIso_ofTuple (hY : π.IsStronglyMinimal) :
    L.DefinableOver A fun u => I.IsIso (I.ofTuple u) := by
  let _ := π.plotSpace
  have h₁ : L.DefinableOver A fun u => ∀ᶠ x in cofinite, ∀ᶠ y in cofinite,
      I.δ (I.ofTuple u x) (I.ofTuple u y) = I.δ x y := by
    refine hY.definableOver_eventually subset_rfl (hY.definableOver_eventually subset_rfl ?_)
    exact I.definableOver_δ_eq subset_rfl (I.definableOver_ofTuple (by fun_prop) (by fun_prop))
      (I.definableOver_ofTuple (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  refine (congrArg (L.DefinableOver A) ?_).mp h₁
  ext u
  exact (and_iff_right (I.definableOver_ofCode_const _)).symm

/-- The relation `Rel τ` depends definably on `τ`. -/
theorem definableOver_rel_ofTuple (hY : π.IsStronglyMinimal) {X : Type*} [PlotSpace L U X]
    {u : X → Fin (4 * π.n) → U} {y y' : X → Y} (hu : L.DefinableOver A u)
    (hy : letI := π.plotSpace; L.DefinableOver A y)
    (hy' : letI := π.plotSpace; L.DefinableOver A y') :
    L.DefinableOver A fun x => I.Rel (I.ofTuple (u x)) (y x) (y' x) := by
  let _ := π.plotSpace
  refine hY.definableOver_eventually subset_rfl ?_
  exact I.definableOver_δ_eq subset_rfl (hy'.comp DefinableOver.fst)
    (I.definableOver_ofTuple (hu.comp DefinableOver.fst) DefinableOver.snd)
    (hy.comp DefinableOver.fst) DefinableOver.snd

/-- **The group of the generic isometries.** Let `I` be a finite invariant on a strongly minimal
sort `Y` over `A`. There is a group `G` that is interpretable over `A` and has the following
properties.

* Every `g : G` has a generic isometry `act g` as a representative, every generic isometry is equal
  to some `act g` at almost all points, `g` is determined by the values of `act g` at almost all
  points, and `act (g * h) = act g ∘ act h` at almost all points. The graph of the action is
  definable over `A`.
* There is a relation `rel g y y'`, definable over `A`, that holds for almost all `y` and
  `y' = act g y`. For every `g`, all but at most `k₀` elements `y` have some `y'` with `rel g y y'`.
  For almost all `y`, there are at most `m₀` such `y'` for every `g`, and for every `y'` there are
  at most `m₀` elements `g` with `rel g y y'`. -/
theorem exists_interpGroup (hY : π.IsStronglyMinimal) :
    ∃ (G : Type w) (_ : Group G) (D : L.InterpGroup U G) (act : G → Y → Y)
      (rel : G → Y → Y → Prop) (k₀ : ℕ),
      D.IsOver A ∧
      (∀ g, I.IsIso (act g)) ∧
      (∀ τ, I.IsIso τ → ∃ g, ∀ᶠ y in cofinite, act g y = τ y) ∧
      (∀ g h, (∀ᶠ y in cofinite, act g y = act h y) → g = h) ∧
      (∀ g h, ∀ᶠ y in cofinite, act (g * h) y = act g (act h y)) ∧
      (letI := π.plotSpace; L.DefinableOver A fun p : ((Fin D.n → U) × Y) × Y =>
        p.1.1 ∈ D.carrier ∧ act (D.proj p.1.1) p.1.2 = p.2) ∧
      (letI := π.plotSpace; L.DefinableOver A fun p : ((Fin D.n → U) × Y) × Y =>
        p.1.1 ∈ D.carrier ∧ rel (D.proj p.1.1) p.1.2 p.2) ∧
      (∀ g, ∀ᶠ y in cofinite, rel g y (act g y)) ∧
      (∀ g, {y | ¬ ∃ y', rel g y y'}.encard ≤ k₀) ∧
      ∀ᶠ y in cofinite, (∀ g, {y' | rel g y y'}.encard ≤ I.m₀) ∧
        ∀ y', {g | rel g y y'}.encard ≤ I.m₀ := by
  let _ := π.plotSpace
  have _ : Infinite Y := hY.1
  obtain ⟨G, _, cl, hsurj, hcl, hmul⟩ := I.exists_group hY
  choose t ht htg using hsurj
  have htcl : ∀ τ, I.IsIso τ → ∀ᶠ y in cofinite, t (cl τ) y = τ y := fun τ hτ =>
    (hcl _ _ (ht _) hτ).1 (htg _)
  have hrel : ∀ τ, I.IsIso τ → I.Rel (t (cl τ)) = I.Rel τ := fun τ hτ => rel_congr (htcl τ hτ)
  have hcan : ∀ τ, I.IsIso τ → I.canonical (t (cl τ)) = I.canonical τ := fun τ hτ => by
    ext x
    rw [canonical, hrel τ hτ, canonical]
  have hiso := I.definableOver_isIso_ofTuple hY
  -- the three relations that define the interpretation
  have hD₂ : L.DefinableOver A fun z : Fin (4 * π.n) ⊕ Fin (4 * π.n) → U =>
      (I.IsIso (I.ofTuple (z ∘ Sum.inl)) ∧ I.IsIso (I.ofTuple (z ∘ Sum.inr))) ∧
        cl (I.ofTuple (z ∘ Sum.inl)) = cl (I.ofTuple (z ∘ Sum.inr)) := by
    have h₁ : L.DefinableOver A fun z : Fin (4 * π.n) ⊕ Fin (4 * π.n) → U =>
        (I.IsIso (I.ofTuple (z ∘ Sum.inl)) ∧ I.IsIso (I.ofTuple (z ∘ Sum.inr))) ∧
          ∀ᶠ y in cofinite, I.ofTuple (z ∘ Sum.inl) y = I.ofTuple (z ∘ Sum.inr) y :=
      ((hiso.comp (by fun_prop)).and (hiso.comp (by fun_prop))).and
        (hY.definableOver_eventually subset_rfl (π.definableOver_eq
          (I.definableOver_ofTuple (by fun_prop) (by fun_prop))
          (I.definableOver_ofTuple (by fun_prop) (by fun_prop))))
    refine (congrArg (L.DefinableOver A) ?_).mp h₁
    ext z
    exact and_congr_right fun h => (hcl _ _ h.1 h.2).symm
  have hD₃ : L.DefinableOver A fun z : (Fin (4 * π.n) ⊕ Fin (4 * π.n)) ⊕ Fin (4 * π.n) → U =>
      (I.IsIso (I.ofTuple (z ∘ Sum.inl ∘ Sum.inl)) ∧ I.IsIso (I.ofTuple (z ∘ Sum.inl ∘ Sum.inr)) ∧
        I.IsIso (I.ofTuple (z ∘ Sum.inr))) ∧ cl (I.ofTuple (z ∘ Sum.inl ∘ Sum.inl)) *
          cl (I.ofTuple (z ∘ Sum.inl ∘ Sum.inr)) = cl (I.ofTuple (z ∘ Sum.inr)) := by
    have h₁ : L.DefinableOver A fun z : (Fin (4 * π.n) ⊕ Fin (4 * π.n)) ⊕ Fin (4 * π.n) → U =>
        (I.IsIso (I.ofTuple (z ∘ Sum.inl ∘ Sum.inl)) ∧
          I.IsIso (I.ofTuple (z ∘ Sum.inl ∘ Sum.inr)) ∧ I.IsIso (I.ofTuple (z ∘ Sum.inr))) ∧
            ∀ᶠ y in cofinite, I.ofTuple (z ∘ Sum.inl ∘ Sum.inl)
              (I.ofTuple (z ∘ Sum.inl ∘ Sum.inr) y) = I.ofTuple (z ∘ Sum.inr) y :=
      ((hiso.comp (by fun_prop)).and ((hiso.comp (by fun_prop)).and (hiso.comp (by fun_prop)))).and
        (hY.definableOver_eventually subset_rfl (π.definableOver_eq
          (I.definableOver_ofTuple (by fun_prop) (I.definableOver_ofTuple (by fun_prop)
            (by fun_prop))) (I.definableOver_ofTuple (by fun_prop) (by fun_prop))))
    refine (congrArg (L.DefinableOver A) ?_).mp h₁
    ext z
    refine and_congr_right fun h => ?_
    rw [← hmul _ _ h.1 h.2.1, hcl _ _ (h.1.comp hY h.2.1) h.2.2]
  let D : L.InterpGroup U G :=
    { n := 4 * π.n
      carrier := {u | I.IsIso (I.ofTuple u)}
      proj := fun u => cl (I.ofTuple u)
      surjOn := fun g _ => by
        obtain ⟨u, hu, h⟩ := (ht g).exists_tuple hY
        exact ⟨u, hu, ((hcl _ _ hu (ht g)).2 h).trans (htg g)⟩
      definable_carrier := (definableOver_iff_definable.1 hiso).mono (subset_univ A)
      definable_eq := (definableOver_iff_definable.1 hD₂).mono (subset_univ A)
      definable_mul := (definableOver_iff_definable.1 hD₃).mono (subset_univ A) }
  have hact : ∀ g, ∀ᶠ x in cofinite, I.canonical (t g) x = t g x := fun g => (ht g).canonical_eq hY
  -- the bound for the number of the elements that are not related to any element
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ g, {y | ¬ ∃ y', I.Rel (t g) y y'}.encard ≤ k₀ := by
    obtain ⟨k, hk⟩ := hY.2 (4 * π.n) (fun u => {y | ¬ ∃ y', I.Rel (I.ofTuple u) y y'})
      ((DefinableOver.ofPred (DefinableOver.not (π.definableOver_exists subset_rfl
        (P := fun (p : (Fin (4 * π.n) → U) × Y) y' => I.Rel (I.ofTuple p.1) p.2 y')
        (I.definableOver_rel_ofTuple hY (by fun_prop) (by fun_prop) (by fun_prop))))).mono
          (subset_univ A))
    refine ⟨k, fun g => ?_⟩
    obtain ⟨u, hu, h⟩ := (ht g).exists_tuple hY
    have h₁ : {y | ¬ ∃ y', I.Rel (t g) y y'}.Finite := (ht g).2.mono fun y hy => ⟨_, hy⟩
    rw [← rel_congr h] at h₁ ⊢
    refine (hk u).resolve_right fun h₂ => ?_
    exact Set.infinite_univ ((h₁.union (finite_of_encard_le_coe h₂)).subset fun y _ => em _)
  refine ⟨G, inferInstance, D, fun g => I.canonical (t g), fun g => I.Rel (t g), k₀,
    ⟨definableOver_iff_definable.1 hiso, definableOver_iff_definable.1 hD₂,
      definableOver_iff_definable.1 hD₃⟩, fun g => ?_, fun τ hτ => ⟨cl τ, ?_⟩, fun g h hgh => ?_,
      fun g h => ?_, ?_, ?_, fun g => ?_, hk₀, ?_⟩
  · exact (ht g).isIso_canonical hY
  · change ∀ᶠ y in cofinite, I.canonical (t (cl τ)) y = τ y
    rw [hcan τ hτ]
    exact hτ.canonical_eq hY
  · rw [← htg g, ← htg h, hcl _ _ (ht g) (ht h)]
    filter_upwards [hgh, hact g, hact h] with y h₁ h₂ h₃
    rw [← h₂, ← h₃, h₁]
  · have h₁ : ∀ᶠ y in cofinite, t (g * h) y = t g (t h y) :=
      (hcl _ _ (ht _) ((ht g).comp hY (ht h))).1 (by rw [hmul _ _ (ht g) (ht h), htg, htg, htg])
    filter_upwards [h₁, hact (g * h), hact h,
      (((ht h).isIso_canonical hY).eventually_comp hY).2 (hact g)] with y h₁ h₂ h₃ h₄
    rw [h₂, h₁, h₄, h₃]
  · refine (congrArg (L.DefinableOver A) ?_).mp
      ((hiso.comp (g := fun p : ((Fin (4 * π.n) → U) × Y) × Y => p.1.1) (by fun_prop)).and
        (π.definableOver_eq (π.definableOver_uniqueOr subset_rfl
          (P := fun (p : ((Fin (4 * π.n) → U) × Y) × Y) y' => I.Rel (I.ofTuple p.1.1) p.1.2 y')
          (d := fun p => p.1.2) (I.definableOver_rel_ofTuple hY (by fun_prop) (by fun_prop)
            (by fun_prop)) (by fun_prop)) (g := fun p => p.2) (by fun_prop)))
    ext p
    refine and_congr_right fun hp => ?_
    change I.canonical (I.ofTuple p.1.1) p.1.2 = p.2 ↔
      I.canonical (t (cl (I.ofTuple p.1.1))) p.1.2 = p.2
    rw [hcan _ hp]
  · refine (congrArg (L.DefinableOver A) ?_).mp
      ((hiso.comp (g := fun p : ((Fin (4 * π.n) → U) × Y) × Y => p.1.1) (by fun_prop)).and
        (I.definableOver_rel_ofTuple hY (u := fun p : ((Fin (4 * π.n) → U) × Y) × Y => p.1.1)
          (y := fun p => p.1.2) (y' := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)))
    ext p
    refine and_congr_right fun hp => ?_
    change I.Rel (I.ofTuple p.1.1) p.1.2 p.2 ↔ I.Rel (t (cl (I.ofTuple p.1.1))) p.1.2 p.2
    rw [hrel _ hp]
  · filter_upwards [(ht g).2, hact g] with y hy hy'
    rw [hy']
    exact hy
  · filter_upwards [I.encard_rel_le hY, I.exists_not_rel hY] with y hy hy'
    refine ⟨fun g => hy (t g), fun y' => ?_⟩
    by_contra h
    obtain ⟨g, hne, hg⟩ := Set.encard_gt_iff_exists_fin.1 h
    exact hy' y' (fun i => t (g i)) (fun i => ht _) (fun i j hij h =>
      hne i j hij (by rw [← htg (g i), ← htg (g j), (hcl _ _ (ht _) (ht _)).2 h])) hg

end FiniteInvariant

end FirstOrder.Language
