module

public import Formalized.P0117.ZeroCurve.LinearDisjoint
import Formalized.P0117.GenericConstants
import Formalized.P0117.ZeroCurve.Copies
import TauCeti.RingTheory.Derivation.Algebraic

/-!
# P0117: an induction on the coefficients of a linear relation

Let `D` be a vector field on a surface, that is, a derivation of a field `F` of transcendence degree
two over `k`, and suppose that `D` has no nonconstant rational first integrals. A solution of `D` in
a differential field `Ω` is an embedding of `F` in `Ω` that is compatible with the derivations.

* `P0117.ValuationStep D`: the following property of `D`. Let the solution `a` be generic over the
  field `B`, and let `K` be a field that is algebraic over `B(a)` and whose constants are in `B`. If
  `a` is not algebraic over `K B`, then `a` is generic over `K`. Here `B` and `K` are algebraically
  closed fields that are closed under the derivation.
* `P0117.le_or_generic_of_valuationStep`: if `D` has this property, then every solution `a` is
  algebraic or generic over every algebraically closed field `K` that is closed under the
  derivation: all values of `a` are in `K`, or `a` is generic over `K`.

## The proof

Suppose that `a` is neither algebraic nor generic over `K`. Then there is a linear relation
`∑ cᵢ a(fᵢ) = 0` with coefficients `cᵢ` in `K`, not all zero, and elements `fᵢ` of `F` that are
linearly independent over `k`. Let `B` be the field of the constants of `K`. By
`P0117.IsSolution.generic_constants`, `a` is generic over `B`. We show by induction on `n` that this
is impossible if the `cᵢ` are in a `B`-space that is spanned by `n` elements
(`P0117.false_of_relation`).

We take two independent copies of `Ω` over the algebraic closure of `K B`. Then the relation holds
for both copies `a₁` and `a₂` of `a`. Let `B₁` be the algebraic closure of `B(a₁)`.

* If `a₂` is generic over `B₁`, we replace `B` by `B₁` and `a` by `a₂`. The relation for `a₁` gives
  a linear relation over `B₁` between the `n` elements. So the `cᵢ` are in the `B₁`-space that is
  spanned by fewer than `n` elements (`P0117.exists_span_card_lt`).
* If `a₂` is not generic over `B₁`, then its minimal linear relation over the first copy of `Ω` is
  defined over `K` and also over `B₁`. So `a` is not generic over the intersection of `K` and the
  algebraic closure of `B(a)` (`P0117.not_generic_inf`). This contradicts the property above.
-/

@[expose] public section

namespace P0117

universe u v w

/-! ### Transport along embeddings -/

section Transport

variable {k F : Type*} {Ω Ω' : Type u} [Field k] [Field F] [Field Ω] [Field Ω'] [Algebra k F]
  [Algebra k Ω] [Algebra k Ω'] {D : Derivation k F F} {δ : Derivation k Ω Ω}
  {δ' : Derivation k Ω' Ω'} {a : F →ₐ[k] Ω} {K : IntermediateField k Ω}

theorem Generic.map (h : Generic a K) (e : Ω →ₐ[k] Ω') :
    Generic (e.comp a) (K.map e) := by
  have h1 := IntermediateField.LinearDisjoint.map h e
  rwa [AlgHom.map_fieldRange] at h1

theorem Stable.map (hK : Stable δ K) {e : Ω →ₐ[k] Ω'} (he : ∀ x, δ' (e x) = e (δ x)) :
    Stable δ' (K.map e) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨δ x, hK x hx, (he x).symm⟩

theorem IsSolution.comp (ha : IsSolution D δ a) {e : Ω →ₐ[k] Ω'} (he : ∀ x, δ' (e x) = e (δ x)) :
    IsSolution D δ' (e.comp a) := fun f => (he (a f)).trans (congrArg e (ha f))

theorem Stable.inf {L : IntermediateField k Ω} (hK : Stable δ K) (hL : Stable δ L) :
    Stable δ (K ⊓ L) := fun x hx => ⟨hK x hx.1, hL x hx.2⟩

theorem isAlgClosed_map [IsAlgClosed K] (e : Ω →ₐ[k] Ω') : IsAlgClosed (K.map e) :=
  IsAlgClosed.of_ringEquiv K _ (K.equivMap e).toRingEquiv

end Transport

/-! ### The relation becomes shorter -/

section Measure

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
  {a : F →ₐ[k] Ω} {B M : IntermediateField k Ω}

/-- Let `∑ cᵢ a(fᵢ) = 0` be a relation, where the elements `fᵢ` are linearly independent over `k`
and the `cᵢ` are not all zero, and let `a` be generic over `B`. If the `cᵢ` are in the `B`-space
spanned by a finite set, then they are in the space over the larger field `M` spanned by a smaller
set, where `M` is a field that contains `B` and the values of `a`. -/
theorem exists_span_card_lt (hg : Generic a B) (hBM : B ≤ M) (haM : a.fieldRange ≤ M) {ι : Type*}
    [Fintype ι] {c : ι → Ω} {f : ι → F} (hf : LinearIndependent k f) (hc : ∃ i, c i ≠ 0)
    (h : ∑ i, c i * a (f i) = 0) {s : Finset Ω} (hs : ∀ i, c i ∈ Submodule.span B (s : Set Ω)) :
    ∃ t : Finset Ω, t.card < s.card ∧ ∀ i, c i ∈ Submodule.span M (t : Set Ω) := by
  classical
  choose β _ hβ using fun i => Submodule.mem_span_finset.1 (hs i)
  let d : Ω → Ω := fun e => ∑ i, (β i e : Ω) * a (f i)
  have hdM (e : Ω) : d e ∈ M :=
    sum_mem fun i _ => mul_mem (hBM (β i e).2) (haM ⟨f i, rfl⟩)
  -- the relation, sorted by the members of `s`
  have h1 : ∑ e ∈ s, d e * e = 0 := by
    rw [← h]
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hβ i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Algebra.smul_def, mul_right_comm]
    rfl
  obtain ⟨e₀, he₀, hd⟩ : ∃ e ∈ s, d e ≠ 0 := by
    by_contra! h2
    obtain ⟨i, hi⟩ := hc
    refine hi ?_
    rw [← hβ i]
    refine Finset.sum_eq_zero fun e he => ?_
    have h3 := Fintype.linearIndependent_iff.1 (hg.linearIndependent hf) (fun i => β i e)
      (h2 e he) i
    rw [h3, zero_smul]
  refine ⟨s.erase e₀, Finset.card_erase_lt_of_mem he₀, fun i => ?_⟩
  have hsub : (s : Set Ω) ⊆ Submodule.span M ((s.erase e₀ : Finset Ω) : Set Ω) := by
    intro e he
    by_cases hee : e = e₀
    · rw [← Finset.add_sum_erase s _ he₀] at h1
      have h4 : e₀ = ∑ e ∈ s.erase e₀, (-((d e₀)⁻¹ * d e)) * e := by
        rw [← sub_eq_zero]
        refine (mul_eq_zero.1 ((?_ : d e₀ * _ = _).trans h1)).resolve_left hd
        rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        field_simp
      have h5 : ∑ e ∈ s.erase e₀, (-((d e₀)⁻¹ * d e)) * e ∈
          Submodule.span M ((s.erase e₀ : Finset Ω) : Set Ω) := sum_mem fun e he =>
        Submodule.smul_mem _ (⟨_, neg_mem (mul_mem (inv_mem (hdM e₀)) (hdM e))⟩ : M)
          (Submodule.subset_span he)
      rw [← h4] at h5
      exact hee ▸ h5
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hee, he⟩))
  rw [← hβ i]
  refine sum_mem fun e he => ?_
  exact Submodule.smul_mem _ (⟨β i e, hBM (β i e).2⟩ : M) (hsub he)

end Measure

/-! ### The induction -/

section Induction

variable {k : Type v} {F : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]

/-- The **valuation step** for the vector field `D`. Let `a` be a solution that is generic over the
algebraically closed field `B`, and let `K` be an algebraically closed field in the algebraic
closure of `B(a)`, such that all constants of `K` are in `B`, and `a` is not algebraic over `K B`.
Then `a` is generic over `K`. All fields are closed under the derivation. -/
def ValuationStep (D : Derivation k F F) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (δ : Derivation k Ω Ω)
    (B K : IntermediateField k Ω) [IsAlgClosed B] [IsAlgClosed K], Stable δ B → Stable δ K →
      ∀ a : F →ₐ[k] Ω, IsSolution D δ a → Generic a B → K ≤ acl (B ⊔ a.fieldRange) →
        (∀ x ∈ K, δ x = 0 → x ∈ B) → ¬ a.fieldRange ≤ acl (K ⊔ B) → Generic a K

/-- There is no linear relation between values of a solution `a` over `K` if `a` is generic over `B`
and not algebraic over `K B`, and all constants of `K` are in `B`. The proof is by induction on the
size of a finite set `s` such that the coefficients of the relation are in the `B`-space that is
spanned by `s`. -/
theorem false_of_relation {D : Derivation k F F} (hV : ValuationStep.{u} D)
    (hF : Algebra.trdeg k F = 2) (n : ℕ) : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
      (δ : Derivation k Ω Ω) (B K : IntermediateField k Ω) [IsAlgClosed B] [IsAlgClosed K],
      Stable δ B → Stable δ K → ∀ a : F →ₐ[k] Ω, IsSolution D δ a → Generic a B →
        (∀ x ∈ K, δ x = 0 → x ∈ B) → ¬ a.fieldRange ≤ acl (K ⊔ B) →
          ∀ {ι : Type w} [Fintype ι] {c : ι → Ω} {f : ι → F}, LinearIndependent k f →
            (∀ i, c i ∈ K) → (∃ i, c i ≠ 0) → ∑ i, c i * a (f i) = 0 →
              ∀ s : Finset Ω, s.card ≤ n → (∀ i, c i ∈ Submodule.span B (s : Set Ω)) → False := by
  induction n with
  | zero =>
    intro Ω _ _ _ δ B K _ _ hB hK a ha hg hconst hn ι _ c f hf hcK hc h s hs hcs
    obtain ⟨i, hi⟩ := hc
    have h1 := hcs i
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs), Finset.coe_empty, Submodule.span_empty,
      Submodule.mem_bot] at h1
    exact hi h1
  | succ n ih =>
    intro Ω _ _ _ δ B K _ _ hB hK a ha hg hconst hn ι _ c f hf hcK hc h s hs hcs
    obtain ⟨Ω', _, _, _, δ', e₁, e₂, he₁, he₂, h12, h21⟩ := exists_two_copies (hK.sup hB).acl
    set M := acl (B ⊔ a.fieldRange) with hM
    have hBM : B ≤ M := le_sup_left.trans le_acl
    have haM : a.fieldRange ≤ M := le_sup_right.trans le_acl
    have hMs : Stable δ M := (hB.sup ha.stable_fieldRange).acl
    have hKA : K ≤ acl (K ⊔ B) := le_sup_left.trans le_acl
    have _ : IsAlgClosed (M.map e₁) := isAlgClosed_map e₁
    have _ : IsAlgClosed (K.map e₁) := isAlgClosed_map e₁
    have _ : IsAlgClosed e₁.fieldRange :=
      IsAlgClosed.of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField e₁).toRingEquiv
    have hmap (L : IntermediateField k Ω) : L.map e₁ ≤ e₁.fieldRange := by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    have hnew : ¬ (e₂.comp a).fieldRange ≤ e₁.fieldRange := fun h => hn (by
      rintro _ ⟨f, rfl⟩
      exact h21 _ (h ⟨f, rfl⟩))
    have hrel : ∑ i, e₁ (c i) * e₂ (a (f i)) = 0 := by
      rw [← map_zero e₂, ← h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, h12 _ (hKA (hcK i))]
    by_cases hg2 : Generic (e₂.comp a) (M.map e₁)
    · -- the second copy is generic over the first one: continue with the larger field `M`
      obtain ⟨t, ht, hct⟩ := exists_span_card_lt hg hBM haM hf hc h hcs
      classical
      refine ih Ω' δ' (M.map e₁) (K.map e₁) (hMs.map he₁) (hK.map he₁) (e₂.comp a) (ha.comp he₂)
        hg2 ?_ (fun h' => hnew (h'.trans (acl_le (sup_le (hmap K) (hmap M))))) hf
        (c := fun i => e₁ (c i)) (fun i => ⟨c i, hcK i, rfl⟩) ?_ hrel (t.image e₁)
        (Finset.card_image_le.trans (Nat.le_of_lt_succ (ht.trans_le hs))) fun i => ?_
      · rintro _ ⟨x, hx, rfl⟩ h0
        refine ⟨x, hBM (hconst x hx (e₁.injective ?_)), rfl⟩
        rw [map_zero]
        exact (he₁ x).symm.trans h0
      · obtain ⟨i, hi⟩ := hc
        exact ⟨i, fun h0 => hi (e₁.injective (h0.trans (map_zero e₁).symm))⟩
      · rw [Finset.coe_image]
        refine Submodule.span_induction (p := fun x _ => e₁ x ∈ Submodule.span (M.map e₁)
          (e₁ '' (t : Set Ω))) (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) ?_ ?_ ?_ (hct i)
        · rw [map_zero]; exact zero_mem _
        · intro x y _ _ hx hy
          rw [map_add]; exact add_mem hx hy
        · intro m x _ hx
          rw [Algebra.smul_def, map_mul]
          exact Submodule.smul_mem _ (⟨e₁ m, m, m.2, rfl⟩ : M.map e₁) hx
    · -- the second copy is not generic over the first one: its relations are defined over `K ∩ M`
      have hnK : ¬ Generic (e₂.comp a) (K.map e₁) := fun hgen => by
        obtain ⟨i, hi⟩ := hc
        have h1 := Fintype.linearIndependent_iff.1 (hgen.linearIndependent hf)
          (fun i => ⟨e₁ (c i), c i, hcK i, rfl⟩) hrel i
        exact hi (e₁.injective ((congrArg Subtype.val h1).trans (map_zero e₁).symm))
      refine not_generic_inf hF (hmap K) (hmap M) hnK hg2 hnew ?_
      have _ : IsAlgClosed ↥(K ⊓ M) := isAlgClosed_inf
      have h1 := hV Ω δ B (K ⊓ M) hB (hK.inf hMs) a ha hg inf_le_right
        (fun x hx => hconst x hx.1) fun h' =>
          hn (h'.trans (acl_mono (sup_le_sup_right inf_le_left B)))
      refine (h1.map e₂).mono ?_
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
      have h2 : y = x := e₁.injective hxy
      subst h2
      exact ⟨y, ⟨hx, hy⟩, (h12 y (hKA hx)).symm⟩

/-- **A solution is algebraic or generic**, if the vector field `D` satisfies the valuation step
and has no nonconstant rational first integral. Here `K` is an algebraically closed field that is
closed under the derivation. -/
theorem le_or_generic_of_valuationStep {D : Derivation k F F} (hV : ValuationStep.{u} D)
    (hF : Algebra.trdeg k F = 2) (hD : ∀ f, D f = 0 → f ∈ (algebraMap k F).range) {Ω : Type u}
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {δ : Derivation k Ω Ω} {a : F →ₐ[k] Ω}
    (ha : IsSolution D δ a) {K : IntermediateField k Ω} [IsAlgClosed K] (hK : Stable δ K) :
    a.fieldRange ≤ K ∨ Generic a K := by
  classical
  by_contra! hcon
  obtain ⟨hn, hg⟩ := hcon
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  -- the constants of `K` form an algebraically closed field
  have hacl : acl (K ⊓ constants δ) = K ⊓ constants δ := by
    refine le_antisymm (fun x hx => ⟨acl_le inf_le_left hx, ?_⟩) le_acl
    exact Derivation.apply_eq_zero_of_isAlgebraic δ (B := (K ⊓ constants δ).toSubalgebra)
      (fun b hb => hb.2) (mem_acl.1 hx)
  have _ : IsAlgClosed ↥(K ⊓ constants δ) := by rw [← hacl]; infer_instance
  -- a linear relation over `K`
  let b := Module.Basis.ofVectorSpace k F
  obtain ⟨s, hs⟩ : ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k F),
      ¬ LinearIndependent K fun i : s => a (b i) := by
    by_contra! h
    exact hg (.of_basis b (linearIndependent_iff_linearIndepOn_finset.2 h))
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hs
  have hle : acl (K ⊔ K ⊓ constants δ) ≤ K := acl_le (sup_le le_rfl inf_le_left)
  refine false_of_relation hV hF _ Ω δ (K ⊓ constants δ) K (hK.inf (stable_constants δ)) hK a ha
    ((ha.generic_constants hD).mono inf_le_right) (fun x hx h0 => ⟨hx, h0⟩)
    (fun h => hn (h.trans hle)) (c := fun i => (c i : Ω)) (f := fun i : s => b i)
    (b.linearIndependent.comp _ Subtype.val_injective) (fun i => (c i).2)
    ⟨i, fun h => hi (Subtype.ext h)⟩ hc (Finset.univ.image fun i => (c i : Ω)) le_rfl fun i =>
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end Induction

end P0117
