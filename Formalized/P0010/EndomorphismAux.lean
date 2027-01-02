module

public import Formalized.Common.SortOver
import Formalized.Common.MinimalSubgroup
import Formalized.Common.SortOverMap
import Mathlib.GroupTheory.OrderOfElement

/-!
# Definable endomorphisms of a strongly minimal group

Let `V` be a commutative strongly minimal group. In this file we construct definable endomorphisms
of `V` from definable sets of pairs of elements of `V`: a minimal definable set `E ⊆ V × V` with
finite fibres that has an infinite intersection with infinitely many of its translates gives rise to
a definable endomorphism of `V` (`P0010.exists_monoidHom_of_minimal`). The theorem is applied in
`Formalized.P0010.Endomorphism`.

## The proof

The set `H` of all `h ∈ V × V` for which the translate of `E` by `h` has an infinite intersection
with `E` is a subgroup of `V × V`, since `E` is minimal. An infinite definable subset of `E` has a
cofinite projection to the first factor, because the fibres of `E` are finite and `V` is strongly
minimal. Hence `H` is definable. The projection of `H` to the first factor is an infinite definable
subgroup of `V`, so it is `V`. The set `F₀` of all `y` such that `(1, y) ∈ H` is finite: for
finitely many elements of `F₀` and almost all `x`, the products of these elements and an element of
the fibre of `E` over `x` belong to this fibre as well. Let `N` be the number of the elements of
`F₀`. Then the `N`-th power of the second component of an element of `H` is a function of the first
component, and this function is the endomorphism.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A : Set U} {V : Type w'} [CommGroup V]

/-- Let `V` be a commutative strongly minimal group, and let `E` be a minimal definable subset of
`V × V` whose fibres over the first coordinate have at most `N₁` elements. Let `T` be a set of
elements `t` of `V × V` for which the translate of `E` by `t` has an infinite intersection with `E`,
and suppose that the first coordinates of the elements of `T` form an infinite set. Then there are a
definable endomorphism `φ` of `V` and a number `N ≥ 1` such that `φ t₁ = t₂ ^ N` for all elements
`(t₁, t₂)` of `T`. -/
theorem exists_monoidHom_of_minimal {π : SortOver L A V} (hπ : π.IsStronglyMinimal)
    (hmul : letI := π.plotSpace; L.DefinableOver (univ : Set U) fun p : V × V => p.1 * p.2)
    {E : Set (V × V)} (hE : letI := π.plotSpace; L.IsDefinableSetOver (univ : Set U) E) {N₁ : ℕ}
    (hfib : ∀ x, {y | (x, y) ∈ E}.encard ≤ N₁)
    (hmin : letI := π.plotSpace; ∀ S ⊆ E, L.IsDefinableSetOver (univ : Set U) S →
      S.Finite ∨ (E \ S).Finite)
    {T : Set (V × V)} (hT : (Prod.fst '' T).Infinite)
    (hTE : ∀ t ∈ T, {p | p ∈ E ∧ t * p ∈ E}.Infinite) :
    ∃ (N : ℕ) (φ : V →* V), 0 < N ∧
      (letI := π.plotSpace; L.DefinableOver (univ : Set U) φ) ∧ ∀ t ∈ T, φ t.1 = t.2 ^ N := by
  let _ := π.plotSpace
  have _ : Infinite V := hπ.1
  have hEinf : E.Infinite := by
    obtain ⟨_, t, ht, rfl⟩ := hT.nonempty
    refine (hTE t ht).mono ?_
    exact fun p hp => hp.1
  -- the stabilizer of `E` modulo finite sets
  let F : V × V → Set (V × V) := fun h => {p | p ∈ E ∧ h * p ∈ E}
  have hF : L.DefinableOver (univ : Set U) F := by
    refine DefinableOver.ofPred (DefinableOver.and (DefinableOver.comp hE DefinableOver.snd)
      (DefinableOver.comp hE (g := fun q : (V × V) × (V × V) => q.1 * q.2) ?_))
    exact (hmul.comp (g := fun q : (V × V) × (V × V) => (q.1.1, q.2.1)) (by fun_prop)).prodMk
      (hmul.comp (g := fun q : (V × V) × (V × V) => (q.1.2, q.2.2)) (by fun_prop))
  have hFX : ∀ h, (F h).Infinite → (E \ F h).Finite := fun h hh =>
    (hmin (F h) (fun x hx => hx.1) (hF.isDefinableSetOver
      ((π.definableOver_const h.1).prodMk (π.definableOver_const h.2)))).resolve_left hh
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (V × V), ∀ h, h ∈ H ↔ (F h).Infinite :=
    Subgroup.exists_of_minimal hEinf hFX
  have hTH : ∀ t ∈ T, t ∈ H := fun t ht => (hH t).2 (hTE t ht)
  -- infinite definable subsets of `E` have cofinite projections, since the fibres are finite
  have hproj : ∀ S ⊆ E, L.IsDefinableSetOver (univ : Set U) S →
      (S.Infinite ↔ ∀ᶠ x in cofinite, ∃ y, (x, y) ∈ S) := by
    intro S hS hSd
    constructor
    · intro hinf
      refine (hπ.eventually_or (π.definableOver_exists (subset_univ A)
        (P := fun x y => (x, y) ∈ S) hSd)).resolve_right fun h => hinf ?_
      have h' : {x | ∃ y, (x, y) ∈ S}.Finite := by simpa using h
      refine (h'.biUnion (t := fun x => Prod.mk x '' {y | (x, y) ∈ E}) fun x _ =>
        (finite_of_encard_le_coe (hfib x)).image _).subset ?_
      rintro ⟨x, y⟩ hxy
      exact mem_biUnion (x := x) ⟨y, hxy⟩ ⟨y, hS hxy, rfl⟩
    · intro h hfin
      obtain ⟨x, ⟨y, hy⟩, hx⟩ := (h.and (hfin.image Prod.fst).eventually_cofinite_notMem).exists
      exact hx ⟨_, hy, rfl⟩
  have hHdef : L.DefinableOver (univ : Set U) fun h => h ∈ H := by
    refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp
      (hπ.definableOver_eventually (subset_univ A) (P := fun (h : V × V) x => ∃ y, (x, y) ∈ F h)
        (π.definableOver_exists (subset_univ A) (P := fun (q : (V × V) × V) y => (q.2, y) ∈ F q.1)
          (DefinableOver.mem (hF.comp (by fun_prop)) (by fun_prop))))
    ext h
    rw [hH]
    exact (hproj (F h) (fun x hx => hx.1) (hF.isDefinableSetOver
      ((π.definableOver_const h.1).prodMk (π.definableOver_const h.2)))).symm
  -- the projection of `H` to the first factor is surjective
  have hsurj : ∀ x, ∃ y, (x, y) ∈ H := by
    have h₁ : H.map (MonoidHom.fst V V) = ⊤ := by
      refine hπ.subgroup_eq_top ?_ (hT.mono ?_)
      · refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp
          (π.definableOver_exists (subset_univ A) (P := fun x y => (x, y) ∈ H) hHdef)
        ext x
        simp
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨t, hTH t ht, rfl⟩
    intro x
    obtain ⟨⟨x', y⟩, h, rfl⟩ := (h₁ ▸ Subgroup.mem_top x : x ∈ H.map (MonoidHom.fst V V))
    exact ⟨y, h⟩
  -- the kernel of this projection is finite
  let F₀ : Subgroup V := H.comap (MonoidHom.inr V V)
  have hF₀ : ∀ y, y ∈ F₀ ↔ (1, y) ∈ H := fun y => Iff.rfl
  have hfin : (F₀ : Set V).Finite := by
    by_contra hinf
    obtain ⟨Q, hQ, hQc⟩ := Set.exists_subset_encard_eq (k := ((N₁ + 1 : ℕ) : ℕ∞))
      (by rw [Set.Infinite.encard_eq hinf]; exact le_top)
    have hQfin : Q.Finite := Set.finite_of_encard_eq_coe hQc
    have h₁ : ∀ᶠ x in cofinite, ∀ z ∈ Q, ∀ y, (x, y) ∈ E → (x, z * y) ∈ E := by
      refine (eventually_all_finite hQfin).2 fun z hz => ?_
      have hz' := hFX _ ((hH _).1 (hQ hz))
      filter_upwards [(hz'.image Prod.fst).eventually_cofinite_notMem] with x hx y hy
      by_contra h
      exact hx ⟨(x, y), ⟨hy, fun h' => h (by simpa using h'.2)⟩, rfl⟩
    obtain ⟨x, hx, y, hy⟩ := (h₁.and ((hproj E subset_rfl hE).1 hEinf)).exists
    have h₂ : ((· * y) '' Q).encard ≤ N₁ := (encard_le_encard (by
      rintro _ ⟨z, hz, rfl⟩
      exact hx z hz y hy)).trans (hfib x)
    rw [(mul_left_injective y).encard_image, hQc] at h₂
    exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self N₁)
  have _ : Finite F₀ := hfin.to_subtype
  -- the power with the order of the kernel is a function of the first coordinate
  choose s hs using hsurj
  have hpow : ∀ x y, (x, y) ∈ H → y ^ Nat.card F₀ = s x ^ Nat.card F₀ := by
    intro x y h
    have h₁ : y * (s x)⁻¹ ∈ F₀ := by
      rw [hF₀]
      simpa using H.mul_mem h (H.inv_mem (hs x))
    have h₂ : (y * (s x)⁻¹) ^ Nat.card F₀ = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h₁⟩ : F₀)))
    rwa [mul_pow, inv_pow, mul_inv_eq_one] at h₂
  refine ⟨Nat.card F₀, MonoidHom.mk' (fun x => s x ^ Nat.card F₀) fun x x' => ?_, Nat.card_pos, ?_,
    fun t ht => (hpow t.1 t.2 (hTH t ht)).symm⟩
  · rw [← mul_pow]
    exact (hpow (x * x') (s x * s x') (H.mul_mem (hs x) (hs x'))).symm
  · have hp : ∀ j : ℕ, L.DefinableOver (univ : Set U) fun y : V => y ^ j := fun j => by
      induction j with
      | zero => simpa using π.definableOver_const 1
      | succ j ih => simpa only [pow_succ] using hmul.comp (ih.prodMk DefinableOver.id)
    refine π.definableOver_of_graph (subset_univ A) ((congrArg (L.DefinableOver _) ?_).mp
      (π.definableOver_exists (subset_univ A) (P := fun (q : V × V) y => (q.1, y) ∈ H ∧
        y ^ Nat.card F₀ = q.2) (DefinableOver.and (hHdef.comp (by fun_prop))
          (π.definableOver_eq ((hp _).comp DefinableOver.snd) (by fun_prop)))))
    ext q
    constructor
    · rintro ⟨y, hy, h⟩
      exact (hpow _ _ hy).symm.trans h
    · exact fun h => ⟨s q.1, hs _, h⟩

end P0010
