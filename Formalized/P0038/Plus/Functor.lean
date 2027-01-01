module

public import Formalized.P0038.Hughes.Ultraproduct
public import Formalized.P0038.Plus.Map
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Functors on infinite sets with injections

Let `F` be a functor from the infinite sets, with injections as morphisms, to groups. We say that
the element `q` of `F S` is *supported* by `B ⊆ S` if the following holds (`P0038.Supports`). If
two injections `f` and `g` on `S` agree on `B`, then `F f q = F g q`. If the image of an
injection `f : R → S` contains `B`, then `q` is in the image of `F f`.

A `P0038.SetFunctor` is such a functor for which all homomorphisms `F f` are injective and every
element has a finite support.

* `P0038.SetFunctor.closureEmb`: for an injection `f : S → T` the closure operator of `F T` extends
  the closure operator of `F S`. *Proof.* Let `x` be outside of the closure of the finite set `A` in
  `F S`, and suppose that `F f x` is in the closure of `F f A` in `F T`. Since the closure
  operator is local, this is true in `F T'` for a set `T'` that consists of the image of `f` and
  finitely many other elements. Let `B` be a finite set that supports `x` and the elements of `A`.
  As `T'` and `S` have the same cardinality, there is an injection `g : T' → S` such that `g ∘ f` is
  the identity on `B`. So `F g` maps `F f x` and `F f A` to `x` and `A`, and `x` is in the closure
  of `A`, a contradiction.
* `P0038.SetFunctor.plus`: the functor `S ↦ (F S)⁺`.
-/

@[expose] public section

universe u

open Set
open scoped Cardinal

namespace P0038

/-! ### Retractions on finite sets -/

/-- Let `S` be infinite, `f : S → T` an injection, and `E ⊆ T` and `B ⊆ S` finite sets. There is an
injection `g` from `f(S) ∪ E` to `S` with `g (f s) = s` for all `s` in `B`. -/
theorem exists_retract_embedding {S T : Type u} [Infinite S] (f : S ↪ T) (E : Finset T) {B : Set S}
    (hB : B.Finite) : ∃ g : {t // t ∈ range f ∪ E} ↪ S, ∀ s ∈ B, g ⟨f s, Or.inl ⟨s, rfl⟩⟩ = s := by
  let j : S → {t // t ∈ range f ∪ E} := fun s => ⟨f s, Or.inl ⟨s, rfl⟩⟩
  have hj : Function.Injective j := fun s s' h => f.injective (congrArg Subtype.val h)
  have hcard : Nonempty ({t // t ∈ range f ∪ E} ≃ S) := by
    refine Cardinal.eq.1 (le_antisymm ?_ (Cardinal.mk_le_of_injective hj))
    refine (Cardinal.mk_union_le _ _).trans ?_
    rw [Cardinal.mk_range_eq f f.injective]
    exact Cardinal.add_le_of_le (Cardinal.aleph0_le_mk S) le_rfl
      ((E.finite_toSet.mk_lt_aleph0.le).trans (Cardinal.aleph0_le_mk S))
  have : Infinite {t // t ∈ range f ∪ E} := .of_injective j hj
  let p : j '' B ↪ S := ⟨fun t => t.2.choose, fun t t' h => by
    have h₁ := t.2.choose_spec.2
    have h₂ := t'.2.choose_spec.2
    change t.2.choose = t'.2.choose at h
    exact Subtype.ext (h₁.symm.trans ((congrArg j h).trans h₂))⟩
  obtain ⟨g, hg⟩ := Cardinal.extend_function_of_lt p
    (((hB.image j).mk_lt_aleph0).trans_le (Cardinal.aleph0_le_mk _)) hcard
  refine ⟨g.toEmbedding, fun s hs => ?_⟩
  have h₁ := hg ⟨j s, s, hs, rfl⟩
  exact h₁.trans (hj (⟨j s, s, hs, rfl⟩ : j '' B).2.choose_spec.2)

/-! ### Supports -/

section Supports

variable {F : Type u → Type u} [∀ S, Group (F S)]
  (m : ∀ (S T : Type u) [Infinite S], (S ↪ T) → F S →* F T) {S : Type u} [Infinite S]

/-- The element `q` of `F S` is **supported** by the subset `B` of `S`. -/
def Supports (B : Set S) (q : F S) : Prop :=
  (∀ (T : Type u) (f g : S ↪ T), EqOn f g B → m S T f q = m S T g q) ∧
    ∀ (R : Type u) [Infinite R] (f : R ↪ S), B ⊆ range f → ∃ r, m R S f r = q

variable {m} {B B' : Set S} {q q' : F S}

theorem Supports.mono (h : Supports m B q) (hB : B ⊆ B') : Supports m B' q :=
  ⟨fun T f g hfg => h.1 T f g (hfg.mono hB), fun R _ f hf => h.2 R f (hB.trans hf)⟩

theorem Supports.one : Supports m ∅ (1 : F S) :=
  ⟨fun T f g _ => by rw [map_one, map_one], fun R _ f _ => ⟨1, map_one _⟩⟩

theorem Supports.mul (h : Supports m B q) (h' : Supports m B' q') :
    Supports m (B ∪ B') (q * q') := by
  refine ⟨fun T f g hfg => ?_, fun R _ f hf => ?_⟩
  · rw [map_mul, map_mul, h.1 T f g (hfg.mono subset_union_left),
      h'.1 T f g (hfg.mono subset_union_right)]
  · obtain ⟨r, hr⟩ := h.2 R f (subset_union_left.trans hf)
    obtain ⟨r', hr'⟩ := h'.2 R f (subset_union_right.trans hf)
    exact ⟨r * r', by rw [map_mul, hr, hr']⟩

theorem Supports.inv (h : Supports m B q) : Supports m B q⁻¹ := by
  refine ⟨fun T f g hfg => ?_, fun R _ f hf => ?_⟩
  · rw [map_inv, map_inv, h.1 T f g hfg]
  · obtain ⟨r, hr⟩ := h.2 R f hf
    exact ⟨r⁻¹, by rw [map_inv, hr]⟩

variable (m S) in
/-- The subgroup of all elements with a finite support. -/
def finSupports : Subgroup (F S) where
  carrier := {q | ∃ B : Set S, B.Finite ∧ Supports m B q}
  mul_mem' := fun ⟨B, hB, h⟩ ⟨B', hB', h'⟩ => ⟨B ∪ B', hB.union hB', h.mul h'⟩
  one_mem' := ⟨∅, finite_empty, .one⟩
  inv_mem' := fun ⟨B, hB, h⟩ => ⟨B, hB, h.inv⟩

end Supports

/-- A functor `F` from the infinite sets, with injections, to groups, such that all homomorphisms
are injective and every element has a finite support. -/
structure SetFunctor (F : Type u → Type u) [∀ S, Group (F S)] where
  /-- the homomorphisms -/
  map : ∀ (S T : Type u) [Infinite S], (S ↪ T) → F S →* F T
  map_refl : ∀ (S : Type u) [Infinite S], map S S (.refl S) = MonoidHom.id _
  map_trans : ∀ {S T U : Type u} [Infinite S] [Infinite T] (f : S ↪ T) (g : T ↪ U),
    (map T U g).comp (map S T f) = map S U (f.trans g)
  injective : ∀ {S T : Type u} [Infinite S] (f : S ↪ T), Function.Injective (map S T f)
  exists_supports : ∀ {S : Type u} [Infinite S] (q : F S),
    ∃ B : Set S, B.Finite ∧ Supports map B q

namespace SetFunctor

variable {F : Type u → Type u} [∀ S, Group (F S)] (𝓕 : SetFunctor F) {S T U : Type u} [Infinite S]

theorem map_map [Infinite T] (f : S ↪ T) (g : T ↪ U) (q : F S) :
    𝓕.map T U g (𝓕.map S T f q) = 𝓕.map S U (f.trans g) q :=
  DFunLike.congr_fun (𝓕.map_trans f g) q

theorem map_refl_apply (q : F S) : 𝓕.map S S (.refl S) q = q := DFunLike.congr_fun (𝓕.map_refl S) q

/-- If `f` is the identity on a support of `q`, then `F f` fixes `q`. -/
theorem map_eq_self {B : Set S} {q : F S} (hq : Supports 𝓕.map B q) (f : S ↪ S)
    (hf : ∀ s ∈ B, f s = s) : 𝓕.map S S f q = q :=
  (hq.1 S f (.refl S) hf).trans (𝓕.map_refl_apply q)

/-- Finitely many elements have a common finite support. -/
theorem exists_supports_of_finite {A : Set (F S)} (hA : A.Finite) :
    ∃ B : Set S, B.Finite ∧ ∀ a ∈ A, Supports 𝓕.map B a := by
  choose B hB hB' using fun q : F S => 𝓕.exists_supports q
  exact ⟨⋃ a ∈ A, B a, hA.biUnion fun a _ => hB a,
    fun a ha => (hB' a).mono (subset_biUnion_of_mem (u := B) ha)⟩

section Retraction

variable (f : S ↪ T) (E : Finset T)

/-- The set that consists of the image of `f` and the finitely many elements of `E`. -/
abbrev Ext : Type u := {t // t ∈ range f ∪ E}

/-- The set `f(S) ∪ E` as a subset of `T`. -/
def incl : Ext f E ↪ T := Function.Embedding.subtype _

/-- The map `f` as a map to `f(S) ∪ E`. -/
def corestr : S ↪ Ext f E :=
  ⟨fun s => ⟨f s, Or.inl ⟨s, rfl⟩⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩

instance : Infinite (Ext f E) := .of_injective _ (corestr f E).injective

/-- The map from `f(S) ∪ E` to `f(S) ∪ E'` for `E ⊆ E'`. -/
def inclOfLe {E E' : Finset T} (h : E ≤ E') : Ext f E ↪ Ext f E' :=
  ⟨fun t => ⟨t, t.2.imp_right fun ht => h ht⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : Ext f E' => (x : T)) h)⟩

omit [Infinite S] in
theorem subset_range_incl : (E : Set T) ⊆ range (incl f E) := fun t ht => ⟨⟨t, Or.inr ht⟩, rfl⟩

end Retraction

/-- For an injection `f : S → T` the closure operator of `F T` extends the closure operator of
`F S`. -/
theorem closureEmb (f : S ↪ T) : ClosureEmb (𝓕.map S T f) where
  injective := 𝓕.injective f
  notMem A hA x hx h := by
    classical
    refine hx ?_
    have : Infinite T := .of_injective f f.injective
    let H : Finset T → Subgroup (F T) := fun E => (𝓕.map _ T (incl f E)).range
    have hH : Monotone H := by
      rintro E E' hE _ ⟨q, rfl⟩
      exact ⟨𝓕.map _ _ (inclOfLe f hE) q, 𝓕.map_map ..⟩
    have hT : ∀ q, ∃ E, q ∈ H E := fun q => by
      obtain ⟨B, hB, hq⟩ := 𝓕.exists_supports q
      obtain ⟨r, hr⟩ := hq.2 _ (incl f hB.toFinset) (by simpa using subset_range_incl f hB.toFinset)
      exact ⟨hB.toFinset, r, hr⟩
    have hf : ∀ E q, 𝓕.map _ T (incl f E) (𝓕.map S _ (corestr f E) q) = 𝓕.map S T f q :=
      fun E q => 𝓕.map_map ..
    obtain ⟨E, hE⟩ := exists_mem_hughesClosure_of_directed hH hT (fun E => ⟨_, hf E x⟩) h
    -- the same in the group `F (f(S) ∪ E)`
    let e := MonoidHom.ofInjective (𝓕.injective (incl f E))
    have he₁ : e (𝓕.map S _ (corestr f E) x) = ⟨_, _, hf E x⟩ := Subtype.ext (hf E x)
    have he₂ : e '' (𝓕.map S _ (corestr f E) '' A) =
        {a : (𝓕.map _ T (incl f E)).range | (a : F T) ∈ 𝓕.map S T f '' A} := by
      ext q
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, (hf E a).symm⟩
      · rintro ⟨a, ha, haq⟩
        exact ⟨_, ⟨a, ha, rfl⟩, Subtype.ext ((hf E a).trans haq)⟩
    have he : 𝓕.map S _ (corestr f E) x ∈ hughesClosure (𝓕.map S _ (corestr f E) '' A) := by
      rw [← mem_hughesClosure_map_iff e, he₁, he₂]
      exact hE
    -- the retraction
    obtain ⟨B, hB, hAB⟩ := 𝓕.exists_supports_of_finite (hA.insert x)
    obtain ⟨g, hg⟩ := exists_retract_embedding f E hB
    have hg' : ∀ q ∈ insert x A, 𝓕.map _ S g (𝓕.map S _ (corestr f E) q) = q := fun q hq => by
      rw [map_map]
      exact 𝓕.map_eq_self (hAB q hq) _ hg
    have h₁ := mem_hughesClosure_map (𝓕.injective g) he
    rw [hg' x (mem_insert ..), ← image_comp] at h₁
    convert h₁
    refine (image_congr fun a ha => ?_).trans (image_id A) |>.symm
    exact hg' a (mem_insert_of_mem x ha)

/-! ### The functor `S ↦ (F S)⁺` -/

/-- The homomorphisms between the free groups on the triples. -/
def freeMap (S T : Type u) [Infinite S] (f : S ↪ T) :
    FreeGroup (Triple (F S)) →* FreeGroup (Triple (F T)) :=
  FreeGroup.map (Triple.map (𝓕.map S T f) (𝓕.closureEmb f))

/-- The homomorphisms between the groups `(F S)⁺`. -/
def plusMap (S T : Type u) [Infinite S] (f : S ↪ T) : Plus (F S) →* Plus (F T) :=
  Plus.map (𝓕.map S T f) (𝓕.closureEmb f)

theorem plusMap_copy (f : S ↪ T) (u : FreeGroup (Triple (F S))) (q : F S) :
    𝓕.plusMap S T f (Plus.copy u q) = Plus.copy (𝓕.freeMap S T f u) (𝓕.map S T f q) :=
  Plus.map_copy ..

theorem tripleMap_map [Infinite T] (f : S ↪ T) (g : T ↪ U) (l : Triple (F S)) :
    Triple.map (𝓕.map T U g) (𝓕.closureEmb g) (Triple.map (𝓕.map S T f) (𝓕.closureEmb f) l) =
      Triple.map (𝓕.map S U (f.trans g)) (𝓕.closureEmb _) l := by
  rw [Triple.map_map]
  exact Triple.map_congr _ (𝓕.map_trans f g) l

theorem freeMap_map [Infinite T] (f : S ↪ T) (g : T ↪ U) (u : FreeGroup (Triple (F S))) :
    𝓕.freeMap T U g (𝓕.freeMap S T f u) = 𝓕.freeMap S U (f.trans g) u := by
  rw [freeMap, freeMap, FreeGroup.map.comp]
  exact congrArg (fun h => FreeGroup.map h u) (funext fun l => 𝓕.tripleMap_map f g l)

theorem plusMap_map [Infinite T] (f : S ↪ T) (g : T ↪ U) (p : Plus (F S)) :
    𝓕.plusMap T U g (𝓕.plusMap S T f p) = 𝓕.plusMap S U (f.trans g) p := by
  rw [plusMap, plusMap, Plus.map_map]
  exact Plus.map_congr _ (𝓕.map_trans f g) p

theorem freeMap_refl (u : FreeGroup (Triple (F S))) : 𝓕.freeMap S S (.refl S) u = u := by
  have h : Triple.map (𝓕.map S S (.refl S)) (𝓕.closureEmb _) = id := funext fun l => by
    rw [Triple.map_congr _ (𝓕.map_refl S), Triple.map_id]
  rw [freeMap, h, FreeGroup.map.id]

theorem plusMap_refl (p : Plus (F S)) : 𝓕.plusMap S S (.refl S) p = p := by
  rw [plusMap, Plus.map_congr _ (𝓕.map_refl S), Plus.map_id]
  rfl

theorem freeMap_injective (f : S ↪ T) : Function.Injective (𝓕.freeMap S T f) :=
  FreeGroup.map_injective (Triple.map_injective _)

/-- Every triple has a finite support. -/
theorem exists_supports_triple (l : Triple (F S)) : ∃ B : Set S, B.Finite ∧
    (∀ (T : Type u) (f g : S ↪ T), EqOn f g B → Triple.map _ (𝓕.closureEmb f) l =
      Triple.map _ (𝓕.closureEmb g) l) ∧
    ∀ (R : Type u) [Infinite R] (f : R ↪ S), B ⊆ range f →
      ∃ l₀, Triple.map _ (𝓕.closureEmb f) l₀ = l := by
  obtain ⟨B, hB, h⟩ := 𝓕.exists_supports_of_finite ((l.finite.insert l.y).insert l.x)
  have hx := h l.x (mem_insert ..)
  have hy := h l.y (mem_insert_of_mem _ (mem_insert ..))
  have hA : ∀ a ∈ l.A, Supports 𝓕.map B a := fun a ha =>
    h a (mem_insert_of_mem _ (mem_insert_of_mem _ ha))
  refine ⟨B, hB, fun T f g hfg => ?_, fun R _ f hf => ?_⟩
  · exact Triple.ext (image_congr fun a ha => (hA a ha).1 T f g hfg) (hx.1 T f g hfg)
      (hy.1 T f g hfg)
  · exact Triple.exists_map_eq _ l (fun a ha => (hA a ha).2 R f hf) (hx.2 R f hf) (hy.2 R f hf)

/-- Every element of the free group on the triples has a finite support. -/
theorem exists_supports_free (u : FreeGroup (Triple (F S))) :
    ∃ B : Set S, B.Finite ∧ Supports 𝓕.freeMap B u := by
  have h : Subgroup.closure (range FreeGroup.of) ≤ finSupports 𝓕.freeMap S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨B, hB, h₁, h₂⟩ := 𝓕.exists_supports_triple l
    refine ⟨B, hB, fun T f g hfg => ?_, fun R _ f hf => ?_⟩
    · rw [freeMap, freeMap, FreeGroup.map.of, FreeGroup.map.of, h₁ T f g hfg]
    · obtain ⟨l₀, hl₀⟩ := h₂ R f hf
      exact ⟨FreeGroup.of l₀, by rw [freeMap, FreeGroup.map.of, hl₀]⟩
  rw [FreeGroup.closure_range_of] at h
  exact h (Subgroup.mem_top u)

theorem supports_copy {B B' : Set S} {u : FreeGroup (Triple (F S))} {q : F S}
    (hu : Supports 𝓕.freeMap B u) (hq : Supports 𝓕.map B' q) :
    Supports (F := fun S => Plus (F S)) 𝓕.plusMap (B ∪ B') (Plus.copy u q) := by
  refine ⟨fun T f g hfg => ?_, fun R _ f hf => ?_⟩
  · rw [plusMap_copy, plusMap_copy, hu.1 T f g (hfg.mono subset_union_left),
      hq.1 T f g (hfg.mono subset_union_right)]
  · obtain ⟨u₀, hu₀⟩ := hu.2 R f (subset_union_left.trans hf)
    obtain ⟨q₀, hq₀⟩ := hq.2 R f (subset_union_right.trans hf)
    exact ⟨Plus.copy u₀ q₀, by rw [plusMap_copy, hu₀, hq₀]⟩

/-- Every element of `(F S)⁺` has a finite support. -/
theorem exists_supports_plus (p : Plus (F S)) :
    ∃ B : Set S, B.Finite ∧ Supports (F := fun S => Plus (F S)) 𝓕.plusMap B p :=
  Plus.mem_of_copy_mem (S := finSupports (F := fun S => Plus (F S)) 𝓕.plusMap S) (fun u q => by
    obtain ⟨B, hB, hu⟩ := 𝓕.exists_supports_free u
    obtain ⟨B', hB', hq⟩ := 𝓕.exists_supports q
    exact ⟨B ∪ B', hB.union hB', 𝓕.supports_copy hu hq⟩) p

end SetFunctor

end P0038
