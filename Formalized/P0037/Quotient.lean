module

public import Formalized.P0037.Subfield
public import Formalized.P0037.Tuples

/-!
# A shared tuple of weight one

Let `R` be a reflexive, transitive relation on real tuples preserved by field automorphisms.
Suppose no two independent generics are related. Follow a decomposition of a generic `x`
until no generic `y` with `R x y` is independent of the tuples chosen so far. Choose such
a `y` over the preceding tuples. The last tuple added forks with every generic `z` satisfying
`R y z`. Conjugation gives the same property for every generic over the new base.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037.Geometry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {F : Type w'} [Field F] (G : Geometry L κ K F) {X Y D A : Set K} {x y z : F}
  {n : ℕ} {R : F → F → Prop}

/-- A common forking witness for all generics `y` satisfying `R x y`. -/
def Shared (R : F → F → Prop) (x : F) : Prop :=
  ∃ A, One L κ G.base A ∧ ∀ y, G.Gen y → R x y → ¬ L.ForkIndep G.base (G.pts y) A

variable {G}

/-- Transfer the witness by a field automorphism. -/
theorem Shared.transfer (hr : ∀ τ : F ≃+* F, ∀ x y, R x y → R (τ x) (τ y))
    (hx : G.Shared R x) (hg : G.Gen x) (hy : G.Gen y) : G.Shared R y := by
  obtain ⟨A, ha, hd⟩ := hx
  obtain ⟨σ, hσ, hxy⟩ := hg.conj hy
  obtain ⟨τ, ht⟩ := G.lift σ hσ
  have he : τ x = y := G.coord.injective ((ht _).trans hxy)
  have ht' (z : F) : G.coord (τ.symm z) = σ.symm ∘ G.coord z := by
    rw [← show σ ∘ G.coord (τ.symm z) = G.coord z by rw [← ht, τ.apply_symm_apply],
      Language.Equiv.symm_comp_comp]
  refine ⟨σ '' A, ha.image hσ, fun z hz hyz hi => ?_⟩
  have hz' : G.Gen (τ.symm z) :=
    ConjOver.trans hz ⟨σ.symm, hσ.symm, (ht' z).symm⟩
  have hr' : R x (τ.symm z) := by
    simpa only [← he, τ.symm_apply_apply] using hr τ.symm y z hyz
  apply hd _ hz' hr'
  simpa only [pts, ht', range_comp, Language.Equiv.symm_image_image] using
    hi.image_of_fixes forkSmall_isInvariant hσ.symm

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]

private theorem first_failure (ht : ∀ x y z, R x y → R y z → R x z)
    (hg : G.Gen x) (hr : R x x) (hf : Frame L κ G.base n X)
    (h : ∀ y, G.Gen y → R x y → ¬ L.ForkIndep G.base (G.pts y) X) :
    ∃ H : Geometry L κ K F, H.Shared R H.a := by
  induction hf with
  | nil =>
    exact (h x hg hr (forkIndep_of_subset (empty_subset _) _).symm).elim
  | @cons n A Y ha _ hy hi ih =>
    have := hy.finite.to_subtype
    have := ha.finite.to_subtype
    by_cases h' : ∀ y, G.Gen y → R x y → ¬ L.ForkIndep G.base (G.pts y) Y
    · exact ih h'
    push Not at h'
    obtain ⟨y, hg', hry, hiy⟩ := h'
    refine ⟨G.extend Y y hg' hiy, A, ha.extend subset_union_left hi.union_base,
      fun z hz hyz hind => ?_⟩
    change L.ConjOver (G.base ∪ Y) (G.coord y) (G.coord z) at hz
    change L.ForkIndep (G.base ∪ Y) (G.pts z) A at hind
    have h' := indep_of_conj hiy hz
    exact h z (hg'.of_conj hz) (ht _ _ _ hry hyz) (by indep only [h', hind])

/-- After extending the base, each generic `x` admits a weight-one tuple shared by all
generics `y` satisfying `R x y`. -/
theorem shared (G : Geometry L κ K F) (hrefl : ∀ x, R x x)
    (ht : ∀ x y z, R x y → R y z → R x z)
    (hr : ∀ τ : F ≃+* F, ∀ x y, R x y → R (τ x) (τ y))
    (hsep : ∀ x y, G.Gen x → G.Gen y → R x y →
      ¬ L.ForkIndep G.base (G.pts x) (G.pts y)) :
    ∃ H : Geometry L κ K F, ∀ x, H.Gen x → H.Shared R x := by
  obtain ⟨X, hx, hs⟩ := G.dim
  have := hx.finite.to_subtype
  obtain ⟨H, ha⟩ := first_failure ht (gen_self (G := G)) (hrefl G.a) hx
    fun y hy hxy hi => hsep _ _ gen_self hy hxy (hs.forward _ hi.symm)
  exact ⟨H, fun _ h => ha.transfer hr gen_self h⟩

/-- To distinguish independent generics one may assume the pair is also independent
of a given parameter. -/
theorem separate (G : Geometry L κ K F)
    (hr : ∀ τ : F ≃+* F, ∀ x y, R x y → R (τ x) (τ y)) (c : F)
    (h : ∀ x y, G.Gen x → G.Gen y → R x y →
      ¬ L.ForkIndep G.base (G.pts y) (G.pts x ∪ G.pts c)) :
    ∀ x y, G.Gen x → G.Gen y → R x y → ¬ L.ForkIndep G.base (G.pts x) (G.pts y) := by
  intro x y hx hy hxy hi
  obtain ⟨σ, hσ, h'⟩ := exists_fixes_forkIndep L G.base (G.pts x ∪ G.pts y) (G.pts c)
  obtain ⟨τ, ht⟩ := G.lift σ hσ
  have hg (z : F) (hz : G.Gen z) : G.Gen (τ z) :=
    ConjOver.trans hz ⟨σ, hσ, (ht z).symm⟩
  refine h _ _ (hg x hx) (hg y hy) (hr τ x y hxy) ?_
  have hij : L.ForkIndep G.base (σ '' G.pts x) (σ '' G.pts y) :=
    hi.image_of_fixes forkSmall_isInvariant hσ
  rw [image_union] at h'
  have hp (z : F) : G.pts (τ z) = σ '' G.pts z := by rw [pts, ht, range_comp]
  rw [hp, hp]
  indep only [h', hij]

end P0037.Geometry
