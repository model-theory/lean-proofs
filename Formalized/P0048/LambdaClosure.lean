module

public import Formalized.P0048.Separable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Formalized.P0048.PointsPow

/-!
# P0048: separable extensions and countable sets

Let `U` be a separable extension of a field `N` of characteristic `p`. If `C` is a subset of `U`,
then `U` need not be a separable extension of `N(C)`. This file shows that every countable subset of
`U` is contained in a countable set `C` for which `U` is a separable extension of `N(C)`
(`P0048.exists_countable_isSeparableHom`).

**The proof.** Let `N U ^ p` be the field that `N` and the `p`-th powers in `U` generate. We take a
countable set `C` that contains `1` and the products of its elements, and that has the following
property: if finitely many elements of `C` satisfy a linear relation with coefficients in `N U ^ p`,
then they satisfy such a relation whose coefficients are linear combinations of elements of `N` with
`p`-th powers of elements of `C` as coefficients (`P0048.exists_countable_closure`). Let `F = N(C)`.
The set `C` generates `F` as a vector space over `N F ^ p`, so it contains a basis `b` of this
vector space. By the property of `C` the basis `b` is also independent over `N U ^ p`. The products
of the elements of `b` with elements of `N` generate `F` over the field of the `p`-th powers of `F`.
If finitely many of these products are independent over the `p`-th powers of `F`, then they are also
independent over the `p`-th powers of `U`, because `U` is separable over `N`. It follows that `U` is
separable over `F`.
-/

@[expose] public section

open Submodule

universe u

namespace P0048

section Closure

variable {U : Type*} [Field U]

/-- Let `T m` be a finite set for every finite family `m` of elements of `U`. Then every countable
set is contained in a countable set that contains `1` and the products of its elements, and that
contains `T m` for all finite families `m` of its elements. -/
theorem exists_countable_closure (T : (Σ r : ℕ, Fin r → U) → Finset U) {A : Set U}
    (hA : A.Countable) : ∃ C : Set U, A ⊆ C ∧ C.Countable ∧ 1 ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x * y ∈ C) ∧
      ∀ m : Σ r : ℕ, Fin r → U, (∀ i, m.2 i ∈ C) → (T m : Set U) ⊆ C := by
  let step (C : Set U) : Set U :=
    C ∪ Set.image2 (· * ·) C C ∪ ⋃ m : Σ r : ℕ, Fin r → C, (T ⟨m.1, fun i => m.2 i⟩ : Set U)
  have hstep (C : Set U) (hC : C.Countable) : (step C).Countable := by
    have : Countable C := hC
    exact (hC.union (hC.image2 hC _)).union (Set.countable_iUnion fun m => Finset.countable_toSet _)
  let C (n : ℕ) : Set U := step^[n] (insert 1 A)
  have hCs (n : ℕ) : C (n + 1) = step (C n) := Function.iterate_succ_apply' _ _ _
  have hmono : Monotone C := monotone_nat_of_le_succ fun n => by
    rw [hCs]
    exact fun x hx => .inl (.inl hx)
  refine ⟨⋃ n, C n, fun x hx => Set.mem_iUnion.2 ⟨0, .inr hx⟩, Set.countable_iUnion fun n => ?_,
    Set.mem_iUnion.2 ⟨0, .inl rfl⟩, fun x hx y hy => ?_, fun m hm => ?_⟩
  · induction n with
    | zero => exact hA.insert 1
    | succ n ih =>
      rw [hCs]
      exact hstep _ ih
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    refine Set.mem_iUnion.2 ⟨max i j + 1, ?_⟩
    rw [hCs]
    exact .inl (.inr ⟨x, hmono (le_max_left i j) hi, y, hmono (le_max_right i j) hj, rfl⟩)
  · choose n hn using fun i => Set.mem_iUnion.1 (hm i)
    let k := Finset.univ.sup n
    have hk (i) : m.2 i ∈ C k := hmono (Finset.le_sup (Finset.mem_univ i)) (hn i)
    intro x hx
    refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
    rw [hCs]
    exact .inr (Set.mem_iUnion.2 ⟨⟨m.1, fun i => ⟨m.2 i, hk i⟩⟩, hx⟩)

end Closure

section Separable

variable {N U : Type u} [Field N] [Field U] [Algebra N U] {p : ℕ}

/-- The elements `m i` of `U` satisfy a linear relation whose coefficients are linear combinations
of elements of `N` with `p`-th powers as coefficients. These are the `p`-th powers of elements of
the set `S`. -/
def HasRelation (p : ℕ) (N : Type u) {U : Type u} [Field N] [Field U] [Algebra N U] {r : ℕ}
    (m : Fin r → U) (S : Set U) : Prop :=
  ∃ (q : ℕ) (β : Fin q → N) (c : Fin r → Fin q → U), (∀ i j, c i j ∈ S) ∧
    ∑ i, (∑ j, c i j ^ p * algebraMap N U (β j)) * m i = 0 ∧
      ∃ i, ∑ j, c i j ^ p * algebraMap N U (β j) ≠ 0

/-- One relation contains only finitely many elements of `U`. -/
theorem exists_finset_hasRelation {r : ℕ} (m : Fin r → U) :
    ∃ T : Finset U, HasRelation p N m Set.univ → HasRelation p N m T := by
  classical
  by_cases h : HasRelation p N m Set.univ
  · obtain ⟨q, β, c, -, h₁, h₂⟩ := h
    exact ⟨Finset.univ.image fun x : Fin r × Fin q => c x.1 x.2, fun _ => ⟨q, β, c, fun i j =>
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩), h₁, h₂⟩⟩
  · exact ⟨∅, fun h' => absurd h' h⟩

/-- Let `F₀` be a subfield of `F` that contains the `p`-th powers, and let `C` be a set that
contains `1` and the products of its elements. Then the field that `C` generates over `F₀` is the
span of `C`. -/
theorem mem_span_of_mem_adjoin {F : Type*} [Field F] [hp : Fact p.Prime] {F₀ : Subfield F}
    (hF₀ : ∀ x : F, x ^ p ∈ F₀) {C : Set F} (hone : 1 ∈ C) (hmul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C)
    {x : F} (hx : x ∈ IntermediateField.adjoin F₀ C) : x ∈ span F₀ C := by
  have hint (y : F) : IsIntegral F₀ y :=
    .of_pow hp.out.pos (isIntegral_algebraMap (x := (⟨y ^ p, hF₀ y⟩ : F₀)))
  have h₁ : x ∈ (IntermediateField.adjoin F₀ C).toSubalgebra := hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ => (hint y).isAlgebraic,
    ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h₁
  let C₁ : Submonoid F := { carrier := C, one_mem' := hone, mul_mem' := fun h h' => hmul _ h _ h' }
  have h₂ : (Submonoid.closure C : Set F) = C :=
    congrArg SetLike.coe (Submonoid.closure_eq C₁)
  rwa [h₂] at h₁

/-- **Countable closure.** Let `U` be a separable extension of `N`. Then every countable subset of
`U` is contained in a countable set `C` such that `U` is a separable extension of `N(C)`. -/
theorem exists_countable_isSeparableHom (p : ℕ) [Fact p.Prime] [CharP N p]
    (h : IsSeparableHom p (algebraMap N U)) {A : Set U} (hA : A.Countable) :
    ∃ C : Set U, A ⊆ C ∧ C.Countable ∧
      IsSeparableHom p (algebraMap (IntermediateField.adjoin N C) U) := by
  classical
  have hcharU : CharP U p := charP_of_injective_algebraMap (algebraMap N U).injective p
  choose T hT using fun m : Σ r : ℕ, Fin r → U => exists_finset_hasRelation (p := p) (N := N) m.2
  obtain ⟨C, hAC, hC, hone, hmul, hTC⟩ := exists_countable_closure T hA
  refine ⟨C, hAC, hC, ?_⟩
  let F := IntermediateField.adjoin N C
  have hCF (x : U) (hx : x ∈ C) : x ∈ F := IntermediateField.subset_adjoin N C hx
  have hcharF : CharP F p := charP_of_injective_algebraMap (algebraMap N F).injective p
  let C' : Set F := {x | (x : U) ∈ C}
  let F₀ : Subfield F := powAdjoin p (Set.range (algebraMap N F))
  -- a basis of `F` over `N F ^ p` in `C`
  obtain ⟨b, hbC, hbspan, hb⟩ := exists_linearIndependent F₀ C'
  have hspan (y : F) : y ∈ span F₀ b := by
    rw [hbspan]
    refine mem_span_of_mem_adjoin (p := p) (F₀ := F₀) (C := C') (pow_mem_powAdjoin _) hone
      (fun x hx y hy => hmul _ hx _ hy) ?_
    obtain ⟨u, hu⟩ := y
    induction hu using IntermediateField.adjoin_induction with
    | mem u hu => exact IntermediateField.subset_adjoin F₀ C' hu
    | algebraMap a =>
      exact (IntermediateField.adjoin F₀ C').algebraMap_mem
        ⟨algebraMap N F a, subset_powAdjoin _ ⟨a, rfl⟩⟩
    | add u v hu hv ihu ihv => exact add_mem ihu ihv
    | inv u hu ihu => exact inv_mem ihu
    | mul u v hu hv ihu ihv => exact mul_mem ihu ihv
  -- this basis is independent over `N U ^ p`
  have hbU (E : Finset F) (hE : (E : Set F) ⊆ b) (w : F → U)
      (hw : ∀ e ∈ E, w e ∈ powAdjoin p (Set.range (algebraMap N U)))
      (hsum : ∑ e ∈ E, w e * (e : U) = 0) : ∀ e ∈ E, w e = 0 := by
    by_contra! hno
    obtain ⟨e₀, he₀, hwe₀⟩ := hno
    let ε : Fin E.card ≃ E := E.equivFin.symm
    let m (i : Fin E.card) : U := ((ε i : F) : U)
    -- a relation with coefficients in `N U ^ p`
    have hrel : HasRelation p N m Set.univ := by
      obtain ⟨q, β, hβ, -, c, hc⟩ := exists_eq_sum_pow_mul (p := p)
        (x := fun i => w (ε i)) fun i => mem_span_of_mem_powAdjoin (hw _ (ε i).2)
      choose a ha using hβ
      refine ⟨q, a, c, fun _ _ => Set.mem_univ _, ?_, ε.symm ⟨e₀, he₀⟩, ?_⟩
      · simp only [ha, ← hc]
        rw [← hsum, ← Finset.sum_coe_sort E]
        exact ε.sum_comp fun e : E => w e * ((e : F) : U)
      · simp only [ha, ← hc, Equiv.apply_symm_apply]
        exact hwe₀
    -- so there is a relation with coefficients in `N F ^ p`
    obtain ⟨q, β, c, hcT, h₁, i₀, h₂⟩ := hT ⟨_, m⟩ hrel
    have hcC (i j) : c i j ∈ C := hTC ⟨_, m⟩ (fun i => hbC (hE (ε i).2)) (hcT i j)
    let f (i : Fin E.card) : F := ∑ j, (⟨c i j, hCF _ (hcC i j)⟩ : F) ^ p * algebraMap N F (β j)
    have hf (i) : f i ∈ F₀ :=
      sum_mem fun j _ => mul_mem (pow_mem_powAdjoin _ _) (subset_powAdjoin _ ⟨β j, rfl⟩)
    have hfU (i) : (f i : U) = ∑ j, c i j ^ p * algebraMap N U (β j) := by
      change algebraMap F U (f i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]; rfl
    have hind : LinearIndependent F₀ fun i : Fin E.card => (ε i : F) :=
      hb.comp (fun i => (⟨ε i, hE (ε i).2⟩ : b)) fun i i' hii =>
        ε.injective (Subtype.ext (congrArg (fun x : b => (x : F)) hii))
    have h₃ := Fintype.linearIndependent_iff.1 hind (fun i => ⟨f i, hf i⟩) (by
      refine (algebraMap F U).injective ?_
      rw [map_zero, ← h₁, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hfU]
      exact map_mul (algebraMap F U) (f i) (ε i)) i₀
    refine h₂ ((hfU i₀).symm.trans ?_)
    exact congrArg (fun x : F₀ => ((x : F) : U)) h₃
  let s : Set F := {y | ∃ a : N, ∃ e ∈ b, y = algebraMap N F a * e}
  have hs (y : F) : y ∈ span (frobenius F p).fieldRange s := by
    have key (a : F) (ha : a ∈ span (frobenius F p).fieldRange (Set.range (algebraMap N F)))
        (e : F) (he : e ∈ b) : a * e ∈ span (frobenius F p).fieldRange s := by
      induction ha using span_induction with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        exact subset_span ⟨n, e, he, rfl⟩
      | zero =>
        rw [zero_mul]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [add_mul]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc]
        exact smul_mem _ c hx
    obtain ⟨m, a, e, rfl⟩ := mem_span_set'.1 (hspan y)
    exact sum_mem fun i _ => key _ (mem_span_of_mem_powAdjoin (a i).2) _ (e i).2
  have hsU {m : ℕ} (β : Fin m → F) (hβ : ∀ j, β j ∈ s) (hβi : LinearIndependentPow p β) :
      LinearIndependentPow p fun j => algebraMap F U (β j) := by
    choose a e he hae using hβ
    intro c hc
    -- collect the terms that belong to one element of the basis
    have h₁ := hbU (Finset.univ.image e) (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact he j) (fun x => ∑ j with e j = x, c j ^ p * algebraMap N U (a j))
      (fun x _ => sum_mem fun j _ => mul_mem (pow_mem_powAdjoin _ _)
        (subset_powAdjoin _ ⟨a j, rfl⟩)) (by
      rw [← hc, ← Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ.image e)
        fun j _ => Finset.mem_image_of_mem e (Finset.mem_univ j)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h₂ : algebraMap F U (β j) = algebraMap N U (a j) * (e j : U) := by
        rw [hae j, map_mul]
        rfl
      change _ = c j ^ p * algebraMap F U (β j)
      rw [h₂, (Finset.mem_filter.1 hj).2, mul_assoc])
    intro j
    have h₂ := h₁ (e j) (Finset.mem_image_of_mem e (Finset.mem_univ j))
    have hfilter (i : Fin m) : i ∈ (Finset.univ.filter fun i => e i = e j) ↔ e i = e j :=
      ⟨fun hi => (Finset.mem_filter.1 hi).2, fun hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    -- the corresponding elements of `N` are independent
    have h₃ : LinearIndependentPow p fun i : {i // e i = e j} => a i := by
      intro d hd i
      let g (i : Fin m) : F := if hi : e i = e j then algebraMap N F (d ⟨i, hi⟩) else 0
      have h₃ : ∑ i, g i ^ p * β i = 0 := by
        have h₄ : ∑ i, g i ^ p * β i =
            ∑ i : {i // e i = e j}, algebraMap N F (d i ^ p * a i) * e j := by
          rw [← Finset.sum_filter_of_ne (p := fun i => e i = e j) fun i _ hne => by
              by_contra hi
              refine hne ?_
              simp only [g, dite_eq_right hi]
              rw [zero_pow (Nat.Prime.ne_zero Fact.out), zero_mul],
            Finset.sum_subtype (Finset.univ.filter fun i => e i = e j) hfilter
              fun i => g i ^ p * β i]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g, dite_eq_left i.2]
          rw [hae, i.2, map_mul, map_pow, mul_assoc]
        rw [h₄, ← Finset.sum_mul, ← map_sum, hd, map_zero, zero_mul]
      have h₄ := hβi g h₃ i
      simp only [g, dite_eq_left i.2] at h₄
      exact (map_eq_zero _).1 h₄
    have h₄ := h.linearIndependentPow h₃
    exact h₄ (fun i => c i) (by
      rw [← h₂]
      exact (Finset.sum_subtype (Finset.univ.filter fun i => e i = e j) hfilter
        fun i => c i ^ p * algebraMap N U (a i)).symm) ⟨j, rfl⟩
  intro n x hx
  obtain ⟨m, β, hβ, hβi, c, hc⟩ := exists_eq_sum_pow_mul (x := x) fun i => hs (x i)
  refine (linearIndependentPow_iff_of_eq_sum (hsU β hβ hβi)
    (c := fun i j => algebraMap F U (c i j)) fun i => ?_).2
      (linearIndependent_map _ ((linearIndependentPow_iff_of_eq_sum hβi hc).1 hx))
  rw [hc, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]

end Separable

end P0048
