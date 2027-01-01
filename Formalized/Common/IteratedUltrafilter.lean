module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Encodable

/-!
# Iterated limits along an ultrafilter, indexed by a linear order

Let `D` be an ultrafilter on a set `X`, and let `ι` be a linear order. There is an ultrafilter `U`
on the set of all functions `x : ι → X` with the following property. If a set `P` of functions
depends only on the values at the indices `i₁ < … < iₙ`, then `P` belongs to `U` if and only if

`∀ᶠ t₁ in D, …, ∀ᶠ tₙ in D, P (x₀[i₁ ↦ t₁, …, iₙ ↦ tₙ])`,

where `x₀` is any function. So limits along `U` of functions that depend on finitely many
coordinates are iterated limits along `D`. An ultrapower with respect to `U`, restricted to such
functions, is the iterated ultrapower along `ι`.

## Main definitions

* `Ultrafilter.iterList D l x`: the ultrafilter of the iterated quantifiers along a list `l` of
  indices, with the base point `x`.
* `Ultrafilter.iter D ι`: the ultrafilter `U`.

## Main results

* `Ultrafilter.eventually_iter_iff`: the property above.
* `Ultrafilter.eventually_iter_comp_iff`: if `σ : ι ↪o ι` is an embedding of the order and `P`
  depends on finitely many coordinates, then `P (x ∘ σ)` holds for almost all `x` if and only if
  `P x` does.
* `exists_orderEmbedding_eqOn`: a strictly increasing map from a finite set of rational numbers to
  the rational numbers extends to an embedding of the order of `ℚ`.
-/

@[expose] public section

open Filter Function

universe u v

namespace Ultrafilter

variable {ι : Type u} {X : Type v}

section List

variable [DecidableEq ι] (D : Ultrafilter X)

/-- The ultrafilter of the iterated quantifiers
`∀ᶠ t₁ in D, …, ∀ᶠ tₙ in D, P (x[i₁ ↦ t₁, …, iₙ ↦ tₙ])` for the list `i₁, …, iₙ` of indices. -/
noncomputable def iterList : List ι → (ι → X) → Ultrafilter (ι → X)
  | [], x => pure x
  | i :: l, x => D.bind fun t => iterList l (update x i t)

variable {D}

theorem eventually_iterList_nil {P : (ι → X) → Prop} {x : ι → X} :
    (∀ᶠ y in (iterList D [] x : Filter (ι → X)), P y) ↔ P x :=
  Filter.eventually_pure

theorem eventually_iterList_cons {P : (ι → X) → Prop} {i : ι} {l : List ι} {x : ι → X} :
    (∀ᶠ y in (iterList D (i :: l) x : Filter (ι → X)), P y) ↔
      ∀ᶠ t in (D : Filter X), ∀ᶠ y in (iterList D l (update x i t) : Filter (ι → X)), P y :=
  Filter.eventually_bind

/-- The values of the base point matter only at the indices on which `P` depends and which are not
in the list. -/
theorem eventually_iterList_congr {P : (ι → X) → Prop} {s : Set ι} (hP : DependsOn P s) :
    ∀ {l : List ι} {x y : ι → X}, (∀ i ∈ s, i ∉ l → x i = y i) →
      ((∀ᶠ z in (iterList D l x : Filter (ι → X)), P z) ↔
        ∀ᶠ z in (iterList D l y : Filter (ι → X)), P z)
  | [], x, y, h => by
    rw [eventually_iterList_nil, eventually_iterList_nil, hP fun i hi => h i hi (by simp)]
  | j :: l, x, y, h => by
    rw [eventually_iterList_cons, eventually_iterList_cons]
    refine eventually_congr (.of_forall fun t => eventually_iterList_congr hP fun i hi hil => ?_)
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, update_self]
    · rw [update_of_ne hij, update_of_ne hij]
      exact h i hi (by simp [hij, hil])

/-- Indices on which `P` does not depend can be left out of the list. -/
theorem eventually_iterList_filter {P : (ι → X) → Prop} {s : Set ι} [DecidablePred (· ∈ s)]
    (hP : DependsOn P s) : ∀ {l : List ι} {x : ι → X}, l.Nodup →
      ((∀ᶠ z in (iterList D l x : Filter (ι → X)), P z) ↔
        ∀ᶠ z in (iterList D (l.filter (· ∈ s)) x : Filter (ι → X)), P z)
  | [], x, _ => Iff.rfl
  | j :: l, x, hl => by
    rw [eventually_iterList_cons]
    by_cases hj : j ∈ s
    · rw [List.filter_cons_of_pos (by simpa using hj), eventually_iterList_cons]
      exact eventually_congr (.of_forall fun t =>
        eventually_iterList_filter hP (List.nodup_cons.1 hl).2)
    · rw [List.filter_cons_of_neg (by simpa using hj),
        ← eventually_iterList_filter hP (List.nodup_cons.1 hl).2]
      refine Iff.trans (eventually_congr (.of_forall fun t =>
        eventually_iterList_congr (y := x) hP fun i hi _ => ?_)) eventually_const
      exact update_of_ne (fun h : i = j => hj (h ▸ hi)) _ _

/-- The iterated quantifiers along the image of a list under an injective map. -/
theorem eventually_iterList_map {σ : ι → ι} (hσ : Injective σ) {P : (ι → X) → Prop} :
    ∀ {l : List ι} {x : ι → X},
      (∀ᶠ z in (iterList D (l.map σ) x : Filter (ι → X)), P (z ∘ σ)) ↔
        ∀ᶠ z in (iterList D l (x ∘ σ) : Filter (ι → X)), P z
  | [], x => by
    rw [List.map_nil, eventually_iterList_nil, eventually_iterList_nil]
  | j :: l, x => by
    rw [List.map_cons, eventually_iterList_cons, eventually_iterList_cons]
    refine eventually_congr (.of_forall fun t => ?_)
    rw [eventually_iterList_map hσ, update_comp_eq_of_injective x hσ]

end List

section Iter

/-- The ultrafilter on the functions `x : ι → X` along which limits of functions of finitely many
coordinates are iterated limits along `D`; the smallest index belongs to the outermost limit. -/
noncomputable def iter (D : Ultrafilter X) (ι : Type u) [LinearOrder ι] : Ultrafilter (ι → X) :=
  (Ultrafilter.of (atTop : Filter (Finset ι))).bind fun F =>
    iterList D (F.sort (· ≤ ·)) fun _ => D.neBot.nonempty.some

variable [LinearOrder ι] {D : Ultrafilter X}

theorem filter_sort_of_subset {F G : Finset ι} (h : F ⊆ G) :
    (G.sort (· ≤ ·)).filter (· ∈ F) = F.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (F.pairwise_sort _) ?_
  · exact (G.pairwise_sort _).filter _
  · refine (List.perm_ext_iff_of_nodup ((G.sort_nodup _).filter _) (F.sort_nodup _)).2 fun i => ?_
    simpa using fun hi => h hi

/-- A set of functions that depends only on the coordinates in the finite set `F` belongs to the
ultrafilter `iter D ι` if and only if it satisfies the iterated quantifiers along `F`, in
increasing order. -/
theorem eventually_iter_iff {P : (ι → X) → Prop} {F : Finset ι} (hP : DependsOn P F) (x : ι → X) :
    (∀ᶠ y in (iter D ι : Filter (ι → X)), P y) ↔
      ∀ᶠ y in (iterList D (F.sort (· ≤ ·)) x : Filter (ι → X)), P y := by
  have key (G : Finset ι) (hG : F ≤ G) (x' : ι → X) :
      (∀ᶠ y in (iterList D (G.sort (· ≤ ·)) x' : Filter (ι → X)), P y) ↔
        ∀ᶠ y in (iterList D (F.sort (· ≤ ·)) x : Filter (ι → X)), P y := by
    rw [eventually_iterList_filter hP (G.sort_nodup _)]
    have : (G.sort (· ≤ ·)).filter (· ∈ (F : Set ι)) = F.sort (· ≤ ·) := by
      simpa using filter_sort_of_subset hG
    rw [this]
    exact eventually_iterList_congr hP fun i hi hil => absurd (by simpa using hi) hil
  refine Filter.eventually_bind.trans ?_
  refine Iff.trans (eventually_congr ?_) (eventually_const (f := (Ultrafilter.of
    (atTop : Filter (Finset ι)) : Filter (Finset ι))))
  have h : ∀ᶠ G in (Ultrafilter.of (atTop : Filter (Finset ι)) : Filter (Finset ι)), F ≤ G :=
    Ultrafilter.of_le _ (eventually_ge_atTop F)
  exact h.mono fun G hG => key G hG _

theorem dependsOn_comp_orderEmbedding {β : Type*} {f : (ι → X) → β} {F : Finset ι}
    (hf : DependsOn f F) (σ : ι ↪o ι) :
    DependsOn (fun x => f (x ∘ σ)) (F.map σ.toEmbedding : Finset ι) := by
  intro x y h
  exact hf fun i hi => h (σ i) (by simpa using hi)

/-- The ultrafilter `iter D ι` is invariant under the embeddings of the order `ι`, as far as sets
are concerned that depend only on finitely many coordinates. -/
theorem eventually_iter_comp_iff {P : (ι → X) → Prop} {F : Finset ι} (hP : DependsOn P F)
    (σ : ι ↪o ι) : (∀ᶠ y in (iter D ι : Filter (ι → X)), P (y ∘ σ)) ↔
      ∀ᶠ y in (iter D ι : Filter (ι → X)), P y := by
  have x : ι → X := fun _ => D.neBot.nonempty.some
  rw [eventually_iter_iff (dependsOn_comp_orderEmbedding hP σ) x, eventually_iter_iff hP (x ∘ σ),
    ← eventually_iterList_map σ.injective]
  rw [show (F.map σ.toEmbedding).sort (· ≤ ·) = (F.sort (· ≤ ·)).map σ from ?_]
  exact (Finset.map_sort (σ.toEmbedding) F _ _ fun i _ j _ => σ.le_iff_le.symm).symm

theorem eventually_iter_singleton_iff {P : X → Prop} (i : ι) :
    (∀ᶠ y in (iter D ι : Filter (ι → X)), P (y i)) ↔ ∀ᶠ t in (D : Filter X), P t := by
  have hP : DependsOn (fun y : ι → X => P (y i)) ({i} : Finset ι) := fun x y h => by
    simp only
    rw [h i (by simp)]
  rw [eventually_iter_iff hP fun _ => D.neBot.nonempty.some, Finset.sort_singleton,
    eventually_iterList_cons]
  simp [eventually_iterList_nil]

theorem eventually_iter_pair_iff {P : X → X → Prop} {i j : ι} (hij : i < j) :
    (∀ᶠ y in (iter D ι : Filter (ι → X)), P (y i) (y j)) ↔
      ∀ᶠ s in (D : Filter X), ∀ᶠ t in (D : Filter X), P s t := by
  have hP : DependsOn (fun y : ι → X => P (y i) (y j)) ({i, j} : Finset ι) := fun x y h => by
    simp only
    rw [h i (by simp), h j (by simp)]
  have hs : ({i, j} : Finset ι).sort (· ≤ ·) = [i, j] := by
    rw [Finset.sort_insert (· ≤ ·) (by simpa using hij.le) (by simpa using hij.ne),
      Finset.sort_singleton]
  rw [eventually_iter_iff hP fun _ => D.neBot.nonempty.some, hs, eventually_iterList_cons]
  refine eventually_congr (.of_forall fun s => ?_)
  rw [eventually_iterList_cons]
  refine eventually_congr (.of_forall fun t => ?_)
  rw [eventually_iterList_nil, update_self, update_of_ne hij.ne, update_self]

end Iter

end Ultrafilter

open Order Order.PartialIso in
/-- A strictly increasing map from a finite set of rational numbers to the rational numbers extends
to an embedding of the order `ℚ` into itself. -/
theorem exists_orderEmbedding_eqOn {s : Finset ℚ} {f : ℚ → ℚ} (hf : StrictMonoOn f s) :
    ∃ σ : ℚ ↪o ℚ, ∀ i ∈ s, σ i = f i := by
  let p : PartialIso ℚ ℚ := ⟨s.image fun i => (i, f i), by
    intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact (hf.cmp_map_eq hi hj).symm⟩
  let I : Ideal (PartialIso ℚ ℚ) := idealOfCofinals p (definedAtLeft ℚ)
  let F (a : ℚ) := funOfIdeal a I (cofinal_meets_idealOfCofinals p _ a)
  have hF (a b : ℚ) : cmp a b = cmp (F a).val (F b).val := by
    obtain ⟨q, hq, ha⟩ := (F a).prop
    obtain ⟨r, hr, hb⟩ := (F b).prop
    obtain ⟨m, _, hqm, hrm⟩ := I.directed _ hq _ hr
    exact m.prop (a, _) (hqm ha) (b, _) (hrm hb)
  refine ⟨OrderEmbedding.ofStrictMono (fun a => (F a).val) fun a b hab => ?_, fun i hi => ?_⟩
  · rw [← cmp_eq_lt_iff] at hab ⊢
    rw [← hab]
    exact (hF a b).symm
  · obtain ⟨q, hq, ha⟩ := (F i).prop
    obtain ⟨m, _, hqm, hpm⟩ := I.directed _ hq _ (mem_idealOfCofinals p (definedAtLeft ℚ))
    have h1 : (i, (F i).val) ∈ m.val := hqm ha
    have h3 : (i, f i) ∈ p.val := Finset.mem_image.2 ⟨i, hi, rfl⟩
    have h2 : (i, f i) ∈ m.val := hpm h3
    have := m.prop _ h1 _ h2
    simp only [cmp_self_eq_eq] at this
    exact cmp_eq_eq_iff _ _ |>.1 this.symm
