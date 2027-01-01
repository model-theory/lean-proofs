module

public import Formalized.P0038.Plus.Functor
public import Mathlib.Order.Filter.Germ.Basic

/-!
# The functors `S ↦ Q_n(S)`

* `P0038.SetFunctor.plusMap_injective`: if `F` is a functor as in `P0038.SetFunctor` and
  `f : S → T` is an injection with `S` infinite, then the homomorphism from `(F S)⁺` to `(F T)⁺` is
  injective. *Proof.* We consider all pairs `i = (E, B)` of a finite subset `E` of `T` and a
  finite subset `B` of `S`. For every pair there is an injection `g_i : f(S) ∪ E → S` such that
  `g_i ∘ f` is the identity on `B`. An element of `(F T)⁺` is a product of finitely many elements
  `q_u`, and they come from `(F (f(S) ∪ E))⁺` if `E` is large enough. So we can apply `g_i` if `i`
  is large enough, and this defines a homomorphism from `(F T)⁺` to the group of germs of families
  in `(F S)⁺` that are indexed by the pairs `i`. It maps the image of `p ∈ (F S)⁺` to the germ of
  the constant family `p`.
* `P0038.SetFunctor.free`, `P0038.SetFunctor.plus`: the functors that map `S` to the free group on
  `S`, and to `(F S)⁺`.
* `P0038.qFunctor`: the functor `S ↦ Q_n(S)`.
-/

@[expose] public section

universe u

open Set Filter

namespace P0038

namespace SetFunctor

variable {F : Type u → Type u} [∀ S, Group (F S)] (𝓕 : SetFunctor F) {S T : Type u} [Infinite S]

section Germ

variable (f : S ↪ T) (g : ∀ E : Finset T, Finset S → (Ext f E ↪ S))

/-- The image of the element `q_u` of `(F T)⁺` under `g_i`, for `i = (E, B)`, if `q` and `u` come
from `f(S) ∪ E`. Otherwise it is `1`. -/
noncomputable def germVal (u : FreeGroup (Triple (F T))) (q : F T) (i : Finset T × Finset S) :
    Plus (F S) := by
  classical
  exact if h : ∃ p : FreeGroup (Triple (F (Ext f i.1))) × F (Ext f i.1),
      𝓕.freeMap _ T (incl f i.1) p.1 = u ∧ 𝓕.map _ T (incl f i.1) p.2 = q then
    𝓕.plusMap _ S (g i.1 i.2) (Plus.copy h.choose.1 h.choose.2) else 1

theorem germVal_eq {i : Finset T × Finset S} {u : FreeGroup (Triple (F T))} {q : F T}
    (u₀ : FreeGroup (Triple (F (Ext f i.1)))) (q₀ : F (Ext f i.1))
    (hu : 𝓕.freeMap _ T (incl f i.1) u₀ = u) (hq : 𝓕.map _ T (incl f i.1) q₀ = q) :
    𝓕.germVal f g u q i = 𝓕.plusMap _ S (g i.1 i.2) (Plus.copy u₀ q₀) := by
  have h : ∃ p : FreeGroup (Triple (F (Ext f i.1))) × F (Ext f i.1),
      𝓕.freeMap _ T (incl f i.1) p.1 = u ∧ 𝓕.map _ T (incl f i.1) p.2 = q := ⟨(u₀, q₀), hu, hq⟩
  rw [germVal, dite_eq_left h, 𝓕.freeMap_injective _ (h.choose_spec.1.trans hu.symm),
    𝓕.injective _ (h.choose_spec.2.trans hq.symm)]

theorem eventually_exists {G : Type u → Type u} [∀ S, Group (G S)]
    {m : ∀ (S T : Type u) [Infinite S], (S ↪ T) → G S →* G T} [Infinite T] {B : Set T}
    (hB : B.Finite) {q : G T} (hq : Supports m B q) :
    ∀ᶠ i : Finset T × Finset S in atTop, ∃ q₀, m _ T (incl f i.1) q₀ = q := by
  filter_upwards [eventually_ge_atTop ((hB.toFinset, ∅) : Finset T × Finset S)] with i hi
  refine hq.2 _ _ fun t ht => subset_range_incl f i.1 ?_
  exact hi.1 (hB.mem_toFinset.2 ht)

variable [Infinite T]

theorem eventually_exists_free (u : FreeGroup (Triple (F T))) :
    ∀ᶠ i : Finset T × Finset S in atTop, ∃ u₀, 𝓕.freeMap _ T (incl f i.1) u₀ = u :=
  have ⟨_, hB, h⟩ := 𝓕.exists_supports_free u
  eventually_exists (G := fun S => FreeGroup (Triple (F S))) f hB h

theorem eventually_exists_elt (q : F T) :
    ∀ᶠ i : Finset T × Finset S in atTop, ∃ q₀, 𝓕.map _ T (incl f i.1) q₀ = q :=
  have ⟨_, hB, h⟩ := 𝓕.exists_supports q
  eventually_exists f hB h

/-- The homomorphism that maps the element `q_u` of `(F T)⁺` to the germ of the family of its images
under the maps `g_i`, for fixed `u`. -/
noncomputable def germHom (u : FreeGroup (Triple (F T))) :
    F T →* Germ (atTop : Filter (Finset T × Finset S)) (Plus (F S)) where
  toFun q := (𝓕.germVal f g u q : Germ _ _)
  map_one' := Germ.coe_eq.2 <| by
    filter_upwards [𝓕.eventually_exists_free f u] with i hi
    obtain ⟨u₀, hu⟩ := hi
    rw [𝓕.germVal_eq f g u₀ 1 hu (map_one _), map_one, map_one]
  map_mul' q q' := by
    rw [← Germ.coe_mul]
    refine Germ.coe_eq.2 ?_
    filter_upwards [𝓕.eventually_exists_free f u, 𝓕.eventually_exists_elt f q,
      𝓕.eventually_exists_elt f q'] with i hi hq hq'
    obtain ⟨⟨u₀, hu⟩, ⟨q₀, hq⟩, q₀', hq'⟩ := hi, hq, hq'
    rw [Pi.mul_apply, 𝓕.germVal_eq f g u₀ q₀ hu hq, 𝓕.germVal_eq f g u₀ q₀' hu hq',
      𝓕.germVal_eq f g u₀ (q₀ * q₀') hu (by rw [map_mul, hq, hq']), map_mul, map_mul]

/-- The homomorphism from `(F T)⁺` to the group of germs of families in `(F S)⁺`. -/
noncomputable def germLift :
    Plus (F T) →* Germ (atTop : Filter (Finset T × Finset S)) (Plus (F S)) :=
  Plus.lift (𝓕.germHom f g)
    (fun u l q hq => Germ.coe_eq.2 <| by
      obtain ⟨B, hB, -, h⟩ := 𝓕.exists_supports_triple l
      filter_upwards [𝓕.eventually_exists_free f u, 𝓕.eventually_exists_elt f q,
        eventually_ge_atTop ((hB.toFinset, ∅) : Finset T × Finset S)] with i hi hi' hi''
      obtain ⟨⟨u₀, hu⟩, q₀, hq₀⟩ := hi, hi'
      obtain ⟨l₀, hl⟩ := h _ (incl f i.1) fun t ht =>
        subset_range_incl f i.1 (hi''.1 (hB.mem_toFinset.2 ht))
      rw [𝓕.germVal_eq f g u₀ q₀ hu hq₀, 𝓕.germVal_eq f g (u₀ * FreeGroup.of l₀) q₀
        (by rw [map_mul, hu, freeMap, FreeGroup.map.of, hl]) hq₀]
      refine congrArg _ (Plus.copy_of_mem_closure u₀ l₀ ?_)
      by_contra hne
      refine (𝓕.closureEmb (incl f i.1)).notMem _ l₀.finite _ hne ?_
      rw [hq₀]
      rw [← hl] at hq
      exact hq)
    (fun u l => Germ.coe_eq.2 <| by
      obtain ⟨B, hB, -, h⟩ := 𝓕.exists_supports_triple l
      filter_upwards [𝓕.eventually_exists_free f u,
        eventually_ge_atTop ((hB.toFinset, ∅) : Finset T × Finset S)] with i hi hi''
      obtain ⟨u₀, hu⟩ := hi
      obtain ⟨l₀, rfl⟩ := h _ (incl f i.1) fun t ht =>
        subset_range_incl f i.1 (hi''.1 (hB.mem_toFinset.2 ht))
      refine (𝓕.germVal_eq f g u₀ l₀.y hu rfl).trans (.trans ?_ (𝓕.germVal_eq f g
        (u₀ * FreeGroup.of l₀) l₀.x (by rw [map_mul, hu, freeMap, FreeGroup.map.of]) rfl).symm)
      exact congrArg _ (Plus.copy_y u₀ l₀))

end Germ

/-- The homomorphisms between the groups `(F S)⁺` are injective. -/
theorem plusMap_injective (f : S ↪ T) : Function.Injective (𝓕.plusMap S T f) := by
  classical
  have : Infinite T := .of_injective f f.injective
  choose g hg using fun (E : Finset T) (B : Finset S) => exists_retract_embedding f E B.finite_toSet
  let c : Plus (F S) →* Germ (atTop : Filter (Finset T × Finset S)) (Plus (F S)) :=
    { toFun := fun p => ((fun _ => p : Finset T × Finset S → Plus (F S)) : Germ _ _)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : (𝓕.germLift f g).comp (𝓕.plusMap S T f) = c := Plus.hom_ext fun u q => by
    rw [MonoidHom.comp_apply, plusMap_copy]
    refine (Plus.lift_copy _ _ _ _ _).trans (Germ.coe_eq.2 ?_)
    obtain ⟨B, hB, hu⟩ := 𝓕.exists_supports_free u
    obtain ⟨B', hB', hq⟩ := 𝓕.exists_supports q
    filter_upwards [eventually_ge_atTop
      ((∅, (hB.union hB').toFinset) : Finset T × Finset S)] with i hi
    refine (𝓕.germVal_eq f g (𝓕.freeMap S _ (corestr f i.1) u) (𝓕.map S _ (corestr f i.1) q)
      (𝓕.freeMap_map ..) (𝓕.map_map ..)).trans ?_
    rw [← plusMap_copy, plusMap_map]
    have h₁ := 𝓕.supports_copy hu hq
    refine (h₁.1 S _ (.refl S) fun s hs => hg i.1 i.2 s ?_).trans (𝓕.plusMap_refl _)
    exact hi.2 ((hB.union hB').mem_toFinset.2 hs)
  intro p p' hp
  have h₁ : c p = c p' := by rw [← h, MonoidHom.comp_apply, hp]; rfl
  exact (Germ.const_inj (l := (atTop : Filter (Finset T × Finset S)))).1 h₁

/-- The functor that maps `S` to `(F S)⁺`. -/
def plus : SetFunctor fun S => Plus (F S) where
  map := 𝓕.plusMap
  map_refl _ := MonoidHom.ext 𝓕.plusMap_refl
  map_trans f g := MonoidHom.ext (𝓕.plusMap_map f g)
  injective := 𝓕.plusMap_injective
  exists_supports := 𝓕.exists_supports_plus

/-- The functor that maps `S` to the free group on `S`. -/
def free : SetFunctor.{u} FreeGroup where
  map _ _ _ f := FreeGroup.map f
  map_refl _ := MonoidHom.ext FreeGroup.map.id
  map_trans f g := MonoidHom.ext fun q => FreeGroup.map.comp f g q
  injective f := FreeGroup.map_injective f.injective
  exists_supports {S} _ q := by
    have h : Subgroup.closure (range FreeGroup.of) ≤
        finSupports (F := FreeGroup) (fun _ _ _ f => FreeGroup.map f) S := by
      rw [Subgroup.closure_le]
      rintro _ ⟨s, rfl⟩
      refine ⟨{s}, finite_singleton s, fun T f g hfg => ?_, fun R _ f hf => ?_⟩
      · rw [FreeGroup.map.of, FreeGroup.map.of, hfg (mem_singleton s)]
      · obtain ⟨r, hr⟩ := hf (mem_singleton s)
        exact ⟨FreeGroup.of r, by rw [FreeGroup.map.of, hr]⟩
    rw [FreeGroup.closure_range_of] at h
    exact h (Subgroup.mem_top q)

end SetFunctor

/-- The functor that maps `S` to the group `Q_n(S)`. -/
def qFunctor : ∀ n : ℕ, SetFunctor.{u} fun S => QGroup S n
  | 0 => SetFunctor.free
  | n + 1 => (qFunctor n).plus

end P0038
