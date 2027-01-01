module

public import Formalized.P0038.Plus.Union
public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# The homomorphisms of the functor are elementary embeddings

Let `F` be a functor from the infinite sets, with injections, to groups, as in `P0038.SetFunctor`.
For every injection `f : S → T` with `S` infinite, the homomorphism `F f` from `F S` to `F T` is an
elementary embedding, in the language of groups
(`P0038.SetFunctor.exists_elementaryEmbedding`).

*Proof.* We use the criterion of Tarski and Vaught. Let `a` be an element of `F T` and `x` a tuple
in `F S`. The elements `a` and `x` have finite supports. So there is a permutation `π` of `T` that
fixes `f s` for all `s` in the support of `x`, and that maps the support of `a` into the image of
`f`. Then the automorphism `F π` of `F T` fixes the image of `x` and maps `a` into the image of
`F S`.
-/

@[expose] public section

universe u

open Set FirstOrder
open scoped Cardinal

namespace P0038.SetFunctor

variable {F : Type u → Type u} [∀ S, Group (F S)] (𝓕 : SetFunctor F) {S T : Type u}

/-- The automorphism of `F T` that belongs to a permutation of `T`. -/
def mapEquiv [Infinite T] (π : T ≃ T) : F T ≃* F T :=
  MonoidHom.toMulEquiv (𝓕.map T T π.toEmbedding) (𝓕.map T T π.symm.toEmbedding)
    (MonoidHom.ext fun q => by
      rw [MonoidHom.comp_apply, map_map, ← Equiv.trans_toEmbedding, Equiv.self_trans_symm]
      exact 𝓕.map_refl_apply q)
    (MonoidHom.ext fun q => by
      rw [MonoidHom.comp_apply, map_map, ← Equiv.trans_toEmbedding, Equiv.symm_trans_self]
      exact 𝓕.map_refl_apply q)

/-- Let `f : S → T` be an injection, `X` a finite set of elements of `F S`, and `a` an element of
`F T`. Some automorphism of `F T` fixes the images of the elements of `X` and maps `a` to the image
of an element of `F S`. -/
theorem exists_mulEquiv_range [Infinite S] (f : S ↪ T) {X : Set (F S)} (hX : X.Finite) (a : F T) :
    ∃ σ : F T ≃* F T, (∀ x ∈ X, σ (𝓕.map S T f x) = 𝓕.map S T f x) ∧
      ∃ b, σ a = 𝓕.map S T f b := by
  have : Infinite T := .of_injective f f.injective
  obtain ⟨B, hB, hB'⟩ := 𝓕.exists_supports_of_finite hX
  obtain ⟨C, hC, -, h₂⟩ := 𝓕.exists_supports a
  obtain ⟨a', rfl⟩ := h₂ _ (incl f hC.toFinset) (by simpa using subset_range_incl f hC.toFinset)
  obtain ⟨C', hC', h₁, -⟩ := 𝓕.exists_supports a'
  obtain ⟨g, hg⟩ := exists_retract_embedding f hC.toFinset hB
  let P : Set T := incl f hC.toFinset '' C' ∪ f '' B
  have hP : ∀ t ∈ P, t ∈ range f ∪ hC.toFinset := by
    rintro _ (⟨t, -, rfl⟩ | ⟨s, -, rfl⟩)
    exacts [t.2, Or.inl ⟨s, rfl⟩]
  let p : P ↪ T := ⟨fun t => f (g ⟨t, hP t t.2⟩), fun t t' h =>
    Subtype.ext (congrArg (fun x : Ext f hC.toFinset => (x : T)) (g.injective (f.injective h)))⟩
  obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt p
    (((hC'.image _).union (hB.image f)).mk_lt_aleph0.trans_le (Cardinal.aleph0_le_mk T))
    ⟨Equiv.refl T⟩
  refine ⟨𝓕.mapEquiv π, fun x hx => ?_, 𝓕.map _ S g a', ?_⟩
  · refine (𝓕.map_map f π.toEmbedding x).trans ((hB' x hx).1 T _ f fun s hs => ?_)
    exact (hπ ⟨f s, Or.inr ⟨s, hs, rfl⟩⟩).trans (congrArg f (hg s hs))
  · refine (𝓕.map_map (incl f hC.toFinset) π.toEmbedding a').trans
      ((h₁ T _ (g.trans f) fun t ht => ?_).trans (𝓕.map_map g f a').symm)
    exact hπ ⟨_, Or.inl ⟨t, ht, rfl⟩⟩

attribute [local instance] TauCeti.Group.structureOfGroup

/-- The homomorphisms `F f` are elementary embeddings. -/
theorem exists_elementaryEmbedding [Infinite S] (f : S ↪ T) :
    ∃ j : F S ↪ₑ[Language.group] F T, ∀ q, j q = 𝓕.map S T f q := by
  let e : F S ↪[Language.group] F T :=
    { toFun := 𝓕.map S T f
      inj' := 𝓕.injective f
      map_fun' := fun c x => by
        have h := (𝓕.map S T f).groupLanguageHom.map_fun c x
        rwa [MonoidHom.coe_groupLanguageHom] at h
      map_rel' := fun r => r.elim }
  refine ⟨e.toElementaryEmbedding fun n φ x a ha => ?_, fun q => rfl⟩
  obtain ⟨σ, hσ, b, hb⟩ := 𝓕.exists_mulEquiv_range f (finite_range x) a
  refine ⟨b, ?_⟩
  rw [← Language.StrongHomClass.realize_boundedFormula σ.groupLanguageEquiv] at ha
  convert ha using 1
  refine funext fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, Function.comp_apply, Fin.snoc_last]
    exact (MulEquiv.groupLanguageEquiv_apply σ a).symm ▸ hb.symm
  · simp only [Function.comp_apply, Fin.snoc_castSucc]
    exact (MulEquiv.groupLanguageEquiv_apply σ _).symm ▸ (hσ (x i) (mem_range_self i)).symm

end P0038.SetFunctor
