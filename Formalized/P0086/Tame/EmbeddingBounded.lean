module

public import Formalized.P0086.Tame.Bounded
public import Formalized.P0086.Tame.ElementarySubfield
import Formalized.Common.ValuedExtension
import Formalized.P0086.General.SaturatedEmbedding
import Formalized.P0086.Tame.BoundedResidue
import Formalized.P0086.Tame.Coarsening
import Formalized.P0086.Tame.EmbeddingCoarse
import Formalized.P0086.Tame.FiniteComplements

/-!
# P0086: the embedding theorem for bounded fields

Let `(U, W)` be a saturated perfect henselian field of characteristic `p` with an elementary
subfield `A₁` that has an archimedean value group, and let `U` be bounded over `A₁`. Let `E` be a
perfect subfield whose value group is divisible and not trivial, and let `(F, V)` be a small perfect
henselian extension of `E` with the same residue field in which `E` is relatively algebraically
closed. We show that `F` has an embedding into `U` over `E`
(`P0086.Tame.exists_ringHom_of_isBoundedOver`).

We use the valuation ring `X` of all elements of `U` whose values are smaller than all values of `E`
that are larger than `1`. Since `U` is saturated, `X` is larger than `W`, and so `U` is tame with
respect to `X` (`Formalized.P0086.Tame.Coarsening`). On `E` both valuation rings are the same. So
the embedding theorem for fields with a tame coarsening can be applied
(`Formalized.P0086.Tame.EmbeddingCoarse`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing TauCeti ValuationSubring

universe w

namespace P0086.Tame

/-! ### The coarsening relative to a subfield -/

section Coarsening

variable {E Ω : Type*} [Field E] [Field Ω] {O : ValuationSubring Ω} {h : E →+* Ω}

/-- The ring of all elements whose values are smaller than all values of `E` that are larger than
`1`. We assume that the value group of `E` is divisible by `2`. -/
def coarsening (O : ValuationSubring Ω) (h : E →+* Ω)
    (hdiv : ∀ e : E, ∃ e' : E, O.valuation (h e') ^ 2 = O.valuation (h e)) :
    ValuationSubring Ω where
  carrier := {z | ∀ e : E, 1 < O.valuation (h e) → O.valuation z < O.valuation (h e)}
  mul_mem' := fun {y z} hy hz e he => by
    obtain ⟨e', he'⟩ := hdiv e
    have h1 : 1 < O.valuation (h e') := by
      rw [← he'] at he
      exact (one_lt_pow_iff_of_nonneg zero_le two_ne_zero).1 he
    rw [map_mul, ← he', sq]
    exact mul_lt_mul'' (hy e' h1) (hz e' h1) zero_le zero_le
  one_mem' := fun e he => by rwa [map_one]
  add_mem' := fun {y z} hy hz e he => Valuation.map_add_lt _ (hy e he) (hz e he)
  zero_mem' := fun e he => by
    rw [map_zero]
    exact zero_lt_one.trans he
  neg_mem' := fun {y} hy e he => by
    rw [Valuation.map_neg]
    exact hy e he
  mem_or_inv_mem' := fun z => by
    rcases le_total (O.valuation z) 1 with h1 | h1
    · exact Or.inl fun e he => h1.trans_lt he
    · refine Or.inr fun e he => lt_of_le_of_lt ?_ he
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h1

variable {hdiv : ∀ e : E, ∃ e' : E, O.valuation (h e') ^ 2 = O.valuation (h e)}

theorem mem_coarsening_iff {z : Ω} : z ∈ coarsening O h hdiv ↔
    ∀ e : E, 1 < O.valuation (h e) → O.valuation z < O.valuation (h e) := Iff.rfl

theorem le_coarsening : O ≤ coarsening O h hdiv := fun z hz _ he =>
  ((O.valuation_le_one_iff z).2 hz).trans_lt he

/-- On the subfield both valuation rings are the same. -/
theorem comap_coarsening : (coarsening O h hdiv).comap h = O.comap h := by
  ext e
  refine ⟨fun he => ?_, fun he => le_coarsening (hdiv := hdiv) he⟩
  refine (O.valuation_le_one_iff _).1 (not_lt.1 fun h1 => ?_)
  exact lt_irrefl _ ((mem_coarsening_iff (hdiv := hdiv)).1 he e h1)

/-- The larger valuation ring is invariant under the automorphisms that fix the subfield and
preserve the valuation. -/
theorem comap_coarsening_eq {σ : Ω →+* Ω} (hσ : O.comap σ = O) (hσh : ∀ e, σ (h e) = h e) :
    (coarsening O h hdiv).comap σ = coarsening O h hdiv := by
  ext z
  rw [ValuationSubring.mem_comap, mem_coarsening_iff, mem_coarsening_iff]
  refine forall₂_congr fun e _ => ?_
  have h1 := O.valuation_comap_lt_iff σ (x := z) (y := h e)
  rw [hσ, hσh] at h1
  exact h1.symm

end Coarsening

/-- Strict inequalities for a larger valuation ring imply strict inequalities. -/
theorem valuation_lt_of_le {K : Type*} [Field K] {O X : ValuationSubring K} (h : O ≤ X) {x y : K}
    (hxy : X.valuation x < X.valuation y) : O.valuation x < O.valuation y := by
  by_contra h1
  rw [not_lt] at h1
  have h2 := ValuationSubring.monotone_mapOfLE O X h h1
  rw [ValuationSubring.mapOfLE_valuation_apply, ValuationSubring.mapOfLE_valuation_apply] at h2
  exact not_lt.2 h2 hxy

/-- **Infinitesimal elements.** Let `(U, W)` be a saturated valued field, and let `E` be a small
subfield whose value group is not trivial and divisible by `2`. Then `U` contains an element whose
value is larger than `1` and smaller than all values of `E` that are larger than `1`. -/
theorem exists_infinitesimal {E U : Type w} [Field E] [Field U] {W : ValuationSubring U}
    {κ : Cardinal.{w}} (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ < κ)
    (hE : #E < κ) {h : E →+* U}
    (hdiv : ∀ e : E, ∃ e' : E, W.valuation (h e') ^ 2 = W.valuation (h e)) (hne : W.comap h ≠ ⊤) :
    ∃ u : U, 1 < W.valuation u ∧
      ∀ e, 1 < W.valuation (h e) → W.valuation u < W.valuation (h e) := by
  classical
  let := W.valStructure
  obtain ⟨e₀, he₀⟩ : ∃ e₀, 1 < W.valuation (h e₀) := by
    by_contra h1
    push Not at h1
    exact hne (ValuationSubring.ext _ _ fun e =>
      iff_of_true ((W.valuation_le_one_iff _).1 (h1 e)) trivial)
  let T (k : Option {e : E // 1 < W.valuation (h e)}) (u : Unit → U) : Prop :=
    k.elim (1 < W.valuation (u ())) fun e => W.valuation (u ()) < W.valuation (h e)
  have hT (k : Option {e : E // 1 < W.valuation (h e)}) :
      ∃ θ : valLang.Formula (E ⊕ Unit), ∀ u, θ.Realize (Sum.elim h u) ↔ T k u := by
    rcases k with _ | e
    · obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w}
        (MvPolynomial.X (Sum.inr ())) (1 : MvPolynomial (E ⊕ Unit) ℤ)
      refine ⟨∼θ, fun u => Formula.realize_not.trans ((hθ U W _).not.trans ?_)⟩
      rw [MvPolynomial.aeval_X, map_one, map_one, not_le]
      rfl
    · obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w}
        (MvPolynomial.X (Sum.inl e.1)) (MvPolynomial.X (Sum.inr ()) : MvPolynomial (E ⊕ Unit) ℤ)
      refine ⟨∼θ, fun u => Formula.realize_not.trans ((hθ U W _).not.trans ?_)⟩
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, not_le]
      rfl
  obtain ⟨u, hu⟩ := hU.exists_forall_of_finset hκ.le (by simpa using hE)
    (by simpa using one_lt_aleph0.trans hκ) h hT fun s => by
      -- the smallest value
      let t : Finset {e : E // 1 < W.valuation (h e)} :=
        insert ⟨e₀, he₀⟩ (s.filterMap id fun a a' b hb hb' => by simp_all)
      obtain ⟨e, he, hmin⟩ := t.exists_min_image (fun e => W.valuation (h e))
        ⟨_, Finset.mem_insert_self _ _⟩
      obtain ⟨e', he'⟩ := hdiv e
      have h1 : 1 < W.valuation (h e') := by
        have h2 := e.2
        rw [← he'] at h2
        exact (one_lt_pow_iff_of_nonneg zero_le two_ne_zero).1 h2
      have h2 : W.valuation (h e') < W.valuation (h e) := by
        rw [← he', sq]
        exact lt_mul_of_one_lt_left (zero_lt_one.trans h1) h1
      refine ⟨fun _ => h e', fun k hk => ?_⟩
      rcases k with _ | k
      · exact h1
      · exact h2.trans_le (hmin k (Finset.mem_insert_of_mem
          ((Finset.mem_filterMap _).2 ⟨some k, hk, rfl⟩)))
  exact ⟨u (), hu none, fun e he => hu (some ⟨e, he⟩)⟩

/-- **The embedding theorem for bounded fields.** Let `(U, W)` be a `κ`-saturated perfect henselian
field of characteristic `p`, and let `A₁` be an elementary subfield with an archimedean value group
such that `U` is bounded over `A₁`. Let `h` be an embedding of a perfect valued field `E` into `U`,
and let the value group of `E` be divisible and not trivial. Let `(F, V)` be a perfect henselian
extension of `E` with fewer than `κ` elements that has the same residue field and in which `E` is
relatively algebraically closed. Then `h` extends to an embedding of the valued field `F` into
`U`. -/
theorem exists_ringHom_of_isBoundedOver {E F U : Type w} [Field E] [Field F] [Field U]
    [PerfectField E] [PerfectField F] [PerfectField U] (p : ℕ) [Fact p.Prime] [CharP U p]
    [Algebra E F] {V : ValuationSubring F} [HenselianLocalRing V] {W : ValuationSubring U}
    [HenselianLocalRing W] {κ : Cardinal.{w}}
    (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ < κ) {A₁ : Subfield U}
    (hA : IsElementarySubfield W A₁) [MulArchimedean (W.comap A₁.subtype).ValueGroup]
    (hb : IsBoundedOver A₁ U) (hF : #F < κ) {h : E →+* U}
    (hWh : W.comap h = V.comap (algebraMap E F)) (hE : V.comap (algebraMap E F) ≠ ⊤)
    (hdiv : ∀ (e : E) (n : ℕ), n ≠ 0 →
      ∃ e' : E, V.valuation (algebraMap E F e' ^ n) = V.valuation (algebraMap E F e))
    (hrel : ∀ y : F, IsAlgebraic E y → ∃ c : E, algebraMap E F c = y)
    (hres : ∀ x ∈ V, ∃ c : E, V.valuation (x - algebraMap E F c) < 1) :
    ∃ f : F →+* U, (∀ e : E, f (algebraMap E F e) = h e) ∧ W.comap f = V := by
  have : CharP E p := (RingHom.charP_iff h h.injective p).2 inferInstance
  have : CharP F p := charP_of_injective_algebraMap (algebraMap E F).injective p
  let Ω := AlgebraicClosure U
  let O : ValuationSubring Ω := W.algebraicExtension Ω
  have hO : O.comap (algebraMap U Ω) = W := comap_algebraicExtension _
  have hOW (x y : U) : O.valuation (algebraMap U Ω x) < O.valuation (algebraMap U Ω y) ↔
      W.valuation x < W.valuation y := by rw [← O.valuation_comap_lt_iff, hO]
  have hdivW (e : E) : ∃ e' : E, W.valuation (h e') ^ 2 = W.valuation (h e) := by
    obtain ⟨e', he'⟩ := hdiv e 2 two_ne_zero
    refine ⟨e', ?_⟩
    rw [← map_pow, ← V.valuation_comap_eq_iff, ← hWh, W.valuation_comap_eq_iff] at he'
    rw [← map_pow, ← map_pow, he']
  let hΩ : E →+* Ω := (algebraMap U Ω).comp h
  have hdivO (e : E) : ∃ e' : E, O.valuation (hΩ e') ^ 2 = O.valuation (hΩ e) := by
    obtain ⟨e', he'⟩ := hdivW e
    refine ⟨e', ?_⟩
    rw [← map_pow, ← hO, O.valuation_comap_eq_iff, map_pow, map_pow] at he'
    exact he'
  -- the larger valuation ring
  have hE' : #E < κ := (mk_le_of_injective (algebraMap E F).injective).trans_lt hF
  obtain ⟨u, hu1, hu⟩ := exists_infinitesimal hU hκ hE' hdivW (by rw [hWh]; exact hE)
  let X := coarsening O hΩ hdivO
  have huX : algebraMap U Ω u ∈ X := mem_coarsening_iff.2 fun e he => by
    have h1 := hOW 1 (h e)
    rw [map_one, map_one, map_one] at h1
    exact (hOW _ _).2 (hu e (h1.1 he))
  have huW : u ∉ W := fun h1 => not_lt.2 ((W.valuation_le_one_iff u).2 h1) hu1
  have hσ (σ : Ω ≃ₐ[U] Ω) : O.comap (σ : Ω →+* Ω) = O := by
    refine eq_of_comap_eq W ?_ hO
    rw [ValuationSubring.comap_comap]
    conv_rhs => rw [← hO]
    exact congrArg O.comap (RingHom.ext fun x => σ.commutes x)
  have hX := isTame_of_le hA p hb hO (le_coarsening (hdiv := hdivO))
    (fun σ => comap_coarsening_eq (hσ σ) fun e => σ.commutes _) huW huX
  have := (isTame_iff.1 hX).2.2.perfectField
  have hWX : W ≤ X.comap (algebraMap U Ω) := by
    intro x hx
    refine le_coarsening (hdiv := hdivO) ?_
    rw [← hO] at hx
    exact hx
  refine exists_ringHom_of_coarsening p hU hκ.le hF (fun x y => valuation_lt_of_le hWX) hWh ?_ hE
    hdiv hrel hres hX (isArtinSchreierFinite_residueField fun n => ?_)
  · have h1 : X.comap hΩ = O.comap hΩ := comap_coarsening
    have h2 : O.comap hΩ = (O.comap (algebraMap U Ω)).comap h := rfl
    rw [ValuationSubring.comap_comap]
    exact h1.trans (h2.trans (by rw [hO, hWh]))
  · obtain ⟨T, hT, -, hTn⟩ := hb.exists_finite (Ω := Ω) n
    exact ⟨T, hT, hTn⟩

end P0086.Tame
