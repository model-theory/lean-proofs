module

public import Formalized.P0109.General.OMinimal.Sorts
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Homeomorph.Defs

/-!
# Definably connected groups are irreducible

Let `Q` be an interpretable group, let `K` be a field, and let `A` be an algebra of functions from
`Q` to `K`. We assume that `A` is a Noetherian ring, that it is invariant under right translations,
and that the set of zeros of every function in `A` is definable. For example, `K` is a definable
field, and `A` is the algebra of the polynomial functions in the entries of the matrices `ρ(q)` and
`ρ(q)⁻¹` for a definable representation `ρ` of `Q`.

If `Q` is definably connected, then `A` has no zero divisors. So the sets that contain the
complement of the set of zeros of a function `a ≠ 0` in `A` form a proper filter on `Q`, and this
filter is invariant under right translations (`exists_filter_of_noetherian`). In the criterion
`P0109.General.nice_of_linked` this filter can be used to say that a subset of `Q` is large.

The proof is the usual one for algebraic groups: the sets of common zeros of functions in `A` are
the closed sets of a Noetherian topology on `Q`. There are only finitely many irreducible
components, and the right translations permute them. So the stabilizer of a component is a definable
subgroup of finite index, and therefore there is only one component.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {Q : Type w} [Group Q]
  {D : L.InterpGroup M Q}

section Topology

variable {K : Type*} [Field K] (A : Subalgebra K (Q → K))

/-- The topology on `Q` whose closed sets are the sets of common zeros of functions in `A`. -/
@[reducible] def zeroTopology : TopologicalSpace Q :=
  .induced (fun q => (⟨RingHom.ker ((Pi.evalRingHom (fun _ : Q => K) q).comp A.val.toRingHom),
    RingHom.ker_isPrime _⟩ : PrimeSpectrum A)) inferInstance

omit [Group Q] in
theorem isClosed_zeroTopology_iff {Z : Set Q} : (letI := zeroTopology A; IsClosed Z) ↔
    ∃ I : Ideal A, Z = {q | ∀ a ∈ I, (a : Q → K) q = 0} := by
  let := zeroTopology A
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal T).1 hT
    exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨_, PrimeSpectrum.isClosed_zeroLocus I, rfl⟩

variable {A} (hA : ∀ a ∈ A, ∀ g : Q, (fun q => a (q * g)) ∈ A)

include hA in
/-- Right translations are continuous. -/
theorem continuous_mul_right_zeroTopology (g : Q) :
    letI := zeroTopology A; Continuous fun q : Q => q * g := by
  let := zeroTopology A
  refine continuous_iff_isClosed.2 fun Z hZ => ?_
  obtain ⟨I, rfl⟩ := (isClosed_zeroTopology_iff A).1 hZ
  refine (isClosed_zeroTopology_iff A).2
    ⟨Ideal.span {a | ∃ b ∈ I, ∀ q, (a : Q → K) q = (b : Q → K) (q * g)}, ?_⟩
  ext q
  constructor
  · intro hq a ha
    refine Submodule.span_induction (p := fun (a : A) _ => (a : Q → K) q = 0) ?_ ?_ ?_ ?_ ha
    · rintro a ⟨b, hb, hab⟩
      rw [hab]
      exact hq b hb
    · rfl
    · intro a b _ _ ha hb
      change (a : Q → K) q + (b : Q → K) q = 0
      rw [ha, hb, add_zero]
    · intro c a _ ha
      change (c : Q → K) q * (a : Q → K) q = 0
      rw [ha, mul_zero]
  · intro hq b hb
    exact hq ⟨_, hA b b.2 g⟩ (Ideal.subset_span ⟨b, hb, fun _ => rfl⟩)

include hA in
/-- If `Q` is definably connected, then it is irreducible. -/
theorem isPreirreducible_univ_zeroTopology [IsNoetherianRing A]
    (hD : ∀ a ∈ A, D.IsDefinable {q | a q = 0}) (hc : IsDefinablyConnected D) :
    letI := zeroTopology A; IsPreirreducible (univ : Set Q) := by
  let := zeroTopology A
  have : TopologicalSpace.NoetherianSpace Q :=
    Topology.IsInducing.noetherianSpace (Topology.IsInducing.induced _)
  -- Closed sets are definable.
  have hclosed (Z : Set Q) (hZ : IsClosed Z) : D.IsDefinable Z := by
    obtain ⟨I, rfl⟩ := (isClosed_zeroTopology_iff A).1 hZ
    obtain ⟨s, rfl⟩ : I.FG := IsNoetherian.noetherian I
    let := plots D
    refine isDefinable_iff_plots.2 ((congrArg _ (funext fun q => propext ?_)).mp
      (.forall_finite fun a : s => isDefinable_iff_plots.1 (hD _ (a : A).2)))
    constructor
    · intro hq a ha
      refine Submodule.span_induction (p := fun (a : A) _ => (a : Q → K) q = 0) ?_ ?_ ?_ ?_ ha
      · exact fun a ha => hq ⟨a, ha⟩
      · rfl
      · intro a b _ _ ha hb
        change (a : Q → K) q + (b : Q → K) q = 0
        rw [ha, hb, add_zero]
      · intro c a _ ha
        change (c : Q → K) q * (a : Q → K) q = 0
        rw [ha, mul_zero]
    · exact fun hq a => hq a (Submodule.subset_span a.2)
  let r (g : Q) : Q ≃ₜ Q :=
    { Equiv.mulRight g with
      continuous_toFun := continuous_mul_right_zeroTopology hA g
      continuous_invFun := continuous_mul_right_zeroTopology hA g⁻¹ }
  let X₀ := irreducibleComponent (1 : Q)
  have hX₀ (g : Q) : (fun q => q * g) ⁻¹' X₀ ∈ irreducibleComponents Q := by
    have h₁ : (fun q => q * g) ⁻¹' X₀ = (r g⁻¹) '' X₀ := by
      ext q
      constructor
      · exact fun hq => ⟨q * g, hq, mul_inv_cancel_right q g⟩
      · rintro ⟨q', hq', rfl⟩
        change q' * g⁻¹ * g ∈ X₀
        rwa [inv_mul_cancel_right]
    rw [h₁]
    refine ⟨isIrreducible_irreducibleComponent.image _ (r g⁻¹).continuous.continuousOn,
      fun T hT hle => ?_⟩
    have h₂ : X₀ ⊆ (r g) '' T := by
      intro q hq
      exact ⟨q * g⁻¹, hle ⟨q, hq, rfl⟩, inv_mul_cancel_right q g⟩
    have h₃ := eq_irreducibleComponent (hT.image _ (r g).continuous.continuousOn).2 h₂
    intro q hq
    refine ⟨q * g, ?_, mul_inv_cancel_right q g⟩
    change q * g ∈ irreducibleComponent 1
    rw [← h₃]
    exact ⟨q, hq, rfl⟩
  -- The stabilizer of the component of `1`.
  let H : Subgroup Q :=
    { carrier := {g | ∀ q, q * g ∈ X₀ ↔ q ∈ X₀}
      mul_mem' := fun {g h} hg hh q => by rw [← mul_assoc, hh, hg]
      one_mem' := fun q => by rw [mul_one]
      inv_mem' := fun {g} hg q => by rw [← hg, inv_mul_cancel_right] }
  have hH : D.IsDefinable (H : Set Q) := by
    let := plots D
    have := isSort_plots D
    have := definableMul_plots D
    have h₁ : L.DefinableOver (univ : Set M) fun q => q ∈ X₀ :=
      isDefinable_iff_plots.1 (hclosed X₀ isClosed_irreducibleComponent)
    exact isDefinable_iff_plots.2 (.forall_sort (.iff (h₁.comp (.mul_group .snd .fst))
      (h₁.comp .snd)))
  have hHf : H.FiniteIndex := by
    have := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := Q)
    have := this.to_subtype
    have h₁ : Finite (Q ⧸ H) := by
      refine Finite.of_injective (β := irreducibleComponents Q)
        (fun x => ⟨(fun q => q * x.out) ⁻¹' X₀, hX₀ _⟩) fun x y hxy => ?_
      have h₂ : (fun q => q * x.out) ⁻¹' X₀ = (fun q => q * y.out) ⁻¹' X₀ :=
        congrArg Subtype.val hxy
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
      intro q
      have h₃ := Set.ext_iff.1 h₂ (q * x.out⁻¹)
      simp only [mem_preimage, inv_mul_cancel_right] at h₃
      rw [← mul_assoc]
      exact h₃.symm
    exact Subgroup.finiteIndex_of_finite_quotient
  have h₁ : X₀ = univ := eq_univ_of_forall fun g => by
    have h₂ : g ∈ H := hc H hH hHf ▸ Subgroup.mem_top g
    have h₃ := (h₂ 1).2 mem_irreducibleComponent
    rwa [one_mul] at h₃
  exact h₁ ▸ isIrreducible_irreducibleComponent.isPreirreducible

include hA in
/-- If `Q` is definably connected, then `A` has no zero divisors. -/
theorem mul_ne_zero_of_isDefinablyConnected [IsNoetherianRing A]
    (hD : ∀ a ∈ A, D.IsDefinable {q | a q = 0}) (hc : IsDefinablyConnected D) {a b : Q → K}
    (ha : a ∈ A) (hb : b ∈ A) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) : a * b ≠ 0 := by
  let := zeroTopology A
  have hopen (a : Q → K) (ha : a ∈ A) : IsOpen {q | a q ≠ 0} := by
    rw [← isClosed_compl_iff]
    refine (isClosed_zeroTopology_iff A).2 ⟨Ideal.span {⟨a, ha⟩}, ?_⟩
    ext q
    constructor
    · intro hq b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      change (c : Q → K) q * a q = 0
      rw [show a q = 0 from not_not.1 hq, mul_zero]
    · exact fun hq => not_not.2 (hq _ (Ideal.mem_span_singleton_self _))
  have hne {a : Q → K} (ha : a ≠ 0) : ((univ : Set Q) ∩ {q | a q ≠ 0}).Nonempty := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 ha
    exact ⟨q, mem_univ q, hq⟩
  obtain ⟨q, -, hq, hq'⟩ := isPreirreducible_univ_zeroTopology hA hD hc _ _ (hopen a ha)
    (hopen b hb) (hne ha₀) (hne hb₀)
  exact fun h => mul_ne_zero hq hq' (congrFun h q)

include hA in
/-- **The filter of large sets.** Let `Q` be definably connected, and let `A` be a Noetherian
algebra of functions on `Q` that is invariant under right translations, such that the sets of zeros
are definable. Then there is a proper filter on `Q` that is invariant under right translations and
contains the set `{q | a q ≠ 0}` for every `a ≠ 0` in `A`. -/
theorem exists_filter_of_noetherian [IsNoetherianRing A]
    (hD : ∀ a ∈ A, D.IsDefinable {q | a q = 0}) (hc : IsDefinablyConnected D) :
    ∃ F : Filter Q, F.NeBot ∧ (∀ g : Q, Filter.Tendsto (· * g) F F) ∧
      ∀ a ∈ A, a ≠ 0 → {q | a q ≠ 0} ∈ F := by
  let F : Filter Q :=
    { sets := {V | ∃ a ∈ A, a ≠ 0 ∧ {q | a q ≠ 0} ⊆ V}
      univ_sets := ⟨1, A.one_mem, one_ne_zero, subset_univ _⟩
      sets_of_superset := fun ⟨a, ha, ha₀, h⟩ h' => ⟨a, ha, ha₀, h.trans h'⟩
      inter_sets := fun ⟨a, ha, ha₀, h⟩ ⟨b, hb, hb₀, h'⟩ => ⟨a * b, A.mul_mem ha hb,
        mul_ne_zero_of_isDefinablyConnected hA hD hc ha hb ha₀ hb₀, fun q hq =>
          ⟨h (left_ne_zero_of_mul hq), h' (right_ne_zero_of_mul hq)⟩⟩ }
  refine ⟨F, Filter.neBot_iff.2 fun h => ?_, fun g V hV => ?_, fun a ha ha₀ =>
    ⟨a, ha, ha₀, subset_rfl⟩⟩
  · obtain ⟨a, -, ha₀, h₁⟩ : (∅ : Set Q) ∈ F := h ▸ Filter.mem_bot
    obtain ⟨q, hq⟩ := Function.ne_iff.1 ha₀
    exact h₁ hq
  · obtain ⟨a, ha, ha₀, h⟩ := hV
    refine ⟨_, hA a ha g, fun h₀ => ha₀ (funext fun q => ?_), fun q hq => h hq⟩
    have := congrFun h₀ (q * g⁻¹)
    rwa [inv_mul_cancel_right] at this

end Topology

end P0109.General
