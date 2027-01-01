module

public import Formalized.P0086.Tame.GermLimit
public import Formalized.P0086.Tame.OrthogonalBasis
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# P0086: counting the values of a finite-dimensional space of functions

Let `C₀` be a countable algebraically closed subfield of a valued field `N`, let `t` be value
transcendental over `C₀`, and let `σ₁, …, σ_q` be automorphisms of `N` that fix `C₀` and `t`.
Let `u` be a finite family of elements of `N`, algebraic over `C₀(t)` and linearly independent
over `C₀`. For `y` in the span of `u` let `ν y` be the greatest value of the elements `σⱼ y`. If
there are at most `S + 1` possible exponents of `ν y ^ e`, and at most `g` of the valuations
`v ∘ σⱼ` are different, then `u` has at most `g * (S + 1)` elements
(`ValuationSubring.card_le_mul_add_one`).

To see this, we pass to a field of germs. There we find an extension `C₁` of `C₀` with the same
values and residues over which the span of `u` has an orthogonal basis. If `g + 1` vectors of the
basis have the same exponent, then after multiplication by scalars they have the same value, and
their leading terms for the `g` valuations are linearly dependent. This contradicts orthogonality.
-/

@[expose] public section

open Filter IsLocalRing Module IntermediateField

namespace ValuationSubring

variable {N : Type*} [Field N] {V : ValuationSubring N} {C₀ : Subfield N}
  {C₁ : Subfield (GermField N)} {t : N}

/-- The automorphism of the field of germs that belongs to an automorphism of `N`. -/
noncomputable def germAut (σ : N ≃+* N) : GermField N ≃+* GermField N :=
  σ.mapGerm ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

theorem germAut_coe (σ : N ≃+* N) (f : ℕ → N) :
    germAut σ (f : GermField N) = ((fun i => σ (f i) : ℕ → N) : GermField N) :=
  σ.mapGerm_coe _ f

theorem germAut_constGerm (σ : N ≃+* N) (x : N) :
    germAut σ (constGerm N x) = constGerm N (σ x) :=
  germAut_coe σ fun _ => x

theorem valuation_germAut_eq {σ τ : N ≃+* N} (h : ∀ x, V.valuation (σ x) = V.valuation (τ x))
    (z : GermField N) :
    V.germRing.valuation (germAut σ z) = V.germRing.valuation (germAut τ z) := by
  induction z using Germ.inductionOn with
  | h f =>
    rw [germAut_coe, germAut_coe]
    refine le_antisymm (V.valuation_germ_le_iff.2 ?_) (V.valuation_germ_le_iff.2 ?_)
    · exact Eventually.of_forall fun i => (h (f i)).le
    · exact Eventually.of_forall fun i => (h (f i)).ge

/-- An automorphism that fixes `C₀` fixes the germs of the sequences in `C₀`. -/
theorem germAut_eq_self {σ : N ≃+* N} (hσ : ∀ c ∈ C₀, σ c = c) {x : GermField N}
    (hx : x ∈ germSubfield C₀) : germAut σ x = x := by
  obtain ⟨f, hf, rfl⟩ := mem_germSubfield_iff.1 hx
  rw [germAut_coe]
  exact congrArg _ (funext fun i => hσ _ (hf i))

/-- An element of `C₁` has the value of an element of `C₀`. -/
theorem exists_valuation_eq_constGerm
    (hnear : ∀ x ∈ C₁, V.germRing.IsNear (C₀.map (constGerm N)) x) {c : GermField N}
    (hc : c ∈ C₁) (hc0 : c ≠ 0) :
    ∃ c₀ ∈ C₀, c₀ ≠ 0 ∧ V.germRing.valuation c = V.germRing.valuation (constGerm N c₀) := by
  obtain ⟨_, ⟨c₀, hc₀, rfl⟩, h⟩ := hnear c hc hc0
  have h1 : V.germRing.valuation c = V.germRing.valuation (constGerm N c₀) := by
    conv_rhs => rw [← sub_sub_cancel c (constGerm N c₀)]
    exact (V.germRing.valuation.map_sub_eq_of_lt_left h).symm
  refine ⟨c₀, hc₀, ?_, h1⟩
  rintro rfl
  rw [map_zero, map_zero, map_eq_zero] at h1
  exact hc0 h1

/-- The germ of `t` is value transcendental over `C₁`. -/
theorem IsValueTranscendental.constGerm (ht : V.IsValueTranscendental C₀ t)
    (hnear : ∀ x ∈ C₁, V.germRing.IsNear (C₀.map (constGerm N)) x) :
    V.germRing.IsValueTranscendental C₁ (constGerm N t) := by
  intro n c hn h
  have hc0 : (c : GermField N) ≠ 0 := by
    intro h0
    rw [show algebraMap C₁ (GermField N) c = (c : GermField N) from rfl, h0, map_zero,
      map_eq_zero, pow_eq_zero_iff hn, map_eq_zero] at h
    exact ht.ne_zero h
  obtain ⟨c₀, hc₀, -, h1⟩ := exists_valuation_eq_constGerm hnear c.2 hc0
  have h2 : V.germRing.valuation (ValuationSubring.constGerm N (t ^ n)) =
      V.germRing.valuation (ValuationSubring.constGerm N c₀) := by
    rw [map_pow, ← h1]
    exact h
  exact ht n ⟨c₀, hc₀⟩ hn (valuation_constGerm_eq_iff.1 h2)

/-- An element that is algebraic over `C₀(t)` is algebraic over `C₁(t)`. -/
theorem isAlgebraic_constGerm (h0 : C₀.map (constGerm N) ≤ C₁) {y : N}
    (hy : IsAlgebraic C₀⟮t⟯ y) : IsAlgebraic C₁⟮constGerm N t⟯ (constGerm N y) := by
  have hle : C₀⟮t⟯ ≤ (C₁⟮constGerm N t⟯.toSubfield.comap (constGerm N)).toIntermediateField
      (K := C₀) fun c => C₁⟮constGerm N t⟯.algebraMap_mem ⟨_, h0 ⟨c, c.2, rfl⟩⟩ :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self C₁ (constGerm N t))
  let φ : C₀⟮t⟯ →+* C₁⟮constGerm N t⟯ :=
    { toFun := fun a => ⟨constGerm N a, hle a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  exact hy.ringHom_of_comp_eq (g := constGerm N) (f := φ) φ.injective rfl

variable {ι : Type*} [Fintype ι] {u : ι → N} {κ : Type*} {σ : κ → N ≃+* N}

/-- The span of the family `u` in the field of germs. -/
noncomputable def germSpan (C₁ : Subfield (GermField N)) (u : ι → N) : Submodule C₁ (GermField N) :=
  Submodule.span C₁ (Set.range fun i => constGerm N (u i))

theorem isAlgebraic_germAut (h0 : C₀.map (constGerm N) ≤ C₁) (h1 : C₁ ≤ germSubfield C₀)
    (hσ : ∀ j, ∀ c ∈ C₀, σ j c = c) (halg : ∀ j i, IsAlgebraic C₀⟮t⟯ (σ j (u i)))
    {z : GermField N} (hz : z ∈ germSpan C₁ u) (j : κ) :
    IsAlgebraic C₁⟮constGerm N t⟯ (germAut (σ j) z) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C₁).1 hz
  rw [map_sum]
  refine mem_algebraicClosure_iff.1 (sum_mem fun i _ => mem_algebraicClosure_iff.2 ?_)
  rw [Algebra.smul_def, map_mul, germAut_constGerm]
  refine IsAlgebraic.mul ?_ (isAlgebraic_constGerm h0 (halg j i))
  rw [show algebraMap C₁ (GermField N) (c i) = (c i : GermField N) from rfl,
    germAut_eq_self (hσ j) (h1 (c i).2)]
  exact isAlgebraic_algebraMap (algebraMap C₁ C₁⟮constGerm N t⟯ (c i))

theorem valuation_germ_eq_iff {f g : ℕ → N} :
    V.germRing.valuation (f : GermField N) = V.germRing.valuation (g : GermField N) ↔
      ∀ᶠ i in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
        V.valuation (f i) = V.valuation (g i) := by
  rw [le_antisymm_iff, V.valuation_germ_le_iff, V.valuation_germ_le_iff, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun i => le_antisymm_iff.symm)

/-- **Exponents of the greatest values.** If the elements of the span of `u` over `C₀` have greatest
values whose `e`-th powers have exponents between `0` and `S`, then the same holds for the span over
`C₁`. -/
theorem exists_hasExponent_germSpan [Finite κ] [IsAlgClosed C₁] {C : Type*} [Field C] [Algebra C N]
    (hC : ∀ c ∈ C₀, ∃ c' : C, algebraMap C N c' = c) (ht : V.IsValueTranscendental C t)
    (ht₀ : V.IsValueTranscendental C₀ t) (h0 : C₀.map (constGerm N) ≤ C₁)
    (h1 : C₁ ≤ germSubfield C₀)
    (hnear : ∀ x ∈ C₁, V.germRing.IsNear (C₀.map (constGerm N)) x)
    (hσ : ∀ j, ∀ c ∈ C₀, σ j c = c) (halg : ∀ j i, IsAlgebraic C₀⟮t⟯ (σ j (u i))) {e S : ℕ}
    (hexp : ∀ y ∈ Submodule.span C₀ (Set.range u), y ≠ 0 → ∀ j₀,
      (∀ j, V.valuation (σ j y) ≤ V.valuation (σ j₀ y)) →
        ∃ s : ℕ, s ≤ S ∧ V.HasExponent C t (V.valuation (σ j₀ y) ^ e) s)
    {z : GermField N} (hz : z ∈ germSpan C₁ u) (hz0 : z ≠ 0) {j₀ : κ}
    (hmax : ∀ j, V.germRing.valuation (germAut (σ j) z) ≤
      V.germRing.valuation (germAut (σ j₀) z)) :
    ∃ s : ℕ, s ≤ S ∧
      V.germRing.HasExponent C₁ (constGerm N t)
        (V.germRing.valuation (germAut (σ j₀) z) ^ e) s := by
  have hT := ht₀.constGerm hnear
  have hz' : germAut (σ j₀) z ≠ 0 := (map_ne_zero_iff _ (germAut (σ j₀)).injective).2 hz0
  obtain ⟨n, hn, r, c₁, hc₁, hr⟩ := hT.exists_hasExponent_pow
    (isAlgebraic_germAut h0 h1 hσ halg hz j₀) hz'
  obtain ⟨c₀, hc₀, hc₀0, hcc⟩ := exists_valuation_eq_constGerm hnear c₁.2
    fun h => hc₁ (Subtype.ext h)
  -- representatives of the coordinates
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C₁).1 hz
  choose f hf hcf using fun i => mem_germSubfield_iff.1 (h1 (c i).2)
  let y (k : ℕ) : N := ∑ i, f i k * u i
  have hy (k : ℕ) : y k ∈ Submodule.span C₀ (Set.range u) :=
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (⟨f i k, hf i k⟩ : C₀) (Submodule.subset_span ⟨i, rfl⟩)
  have hzy : z = (y : GermField N) := by
    let q : (ℕ → N) →+* GermField N :=
      Germ.coeRingHom ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
    have h2 : (y : GermField N) = q (∑ i, f i * fun _ => u i) := by
      refine congrArg q (funext fun k => ?_)
      simp [y, Finset.sum_apply]
    rw [h2, map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Algebra.smul_def, show algebraMap C₁ (GermField N) (c i) = (c i : GermField N)
      from rfl, hcf i]
    rfl
  -- an index at which everything is as in the limit
  have ha : ∀ᶠ k in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), y k ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun h => hz0 ?_
    rw [hzy]
    exact Germ.coe_eq.2 h
  have hb : ∀ᶠ k in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∀ j, V.valuation (σ j (y k)) ≤ V.valuation (σ j₀ (y k)) := by
    refine eventually_all.2 fun j => ?_
    have h2 := hmax j
    rw [hzy, germAut_coe, germAut_coe] at h2
    exact V.valuation_germ_le_iff.1 h2
  have hd : ∀ᶠ k in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      V.valuation (σ j₀ (y k) ^ n) = V.valuation (c₀ * t ^ r) := by
    refine valuation_germ_eq_iff.1 ?_
    have h2 : V.germRing.valuation (constGerm N (c₀ * t ^ r)) =
        V.germRing.valuation (germAut (σ j₀) z) ^ n := by
      rw [hr, map_mul, map_mul, map_mul, map_zpow₀, ← hcc]
      rfl
    rw [← map_pow, hzy, germAut_coe] at h2
    exact h2.symm
  obtain ⟨k, hka, hkb, hkd⟩ := (ha.and (hb.and hd)).exists
  obtain ⟨s, hs, hse⟩ := hexp (y k) (hy k) hka j₀ hkb
  refine ⟨s, hs, ?_⟩
  -- the relation between the exponents
  obtain ⟨c', hc'⟩ := hC c₀ hc₀
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    exact hc₀0 (by rw [← hc', map_zero])
  have hkn : V.HasExponent C t (V.valuation (σ j₀ (y k)) ^ n) r :=
    ⟨c', hc'0, by rw [← map_pow, hkd, hc']⟩
  have hrel : (s : ℤ) * n = r * e := by
    have h2 := hse.pow n
    have h3 := hkn.pow e
    rw [← pow_mul, mul_comm e n, pow_mul] at h2
    exact h2.unique ht h3
  -- an `n`-th root in `C₁`
  obtain ⟨b, hb'⟩ := IsAlgClosed.exists_pow_nat_eq (c₁ ^ e) (pos_iff_ne_zero.2 hn)
  refine ⟨b, ?_, (pow_left_inj₀ zero_le zero_le hn).1 ?_⟩
  · rintro rfl
    rw [zero_pow hn] at hb'
    exact pow_ne_zero e hc₁ hb'.symm
  · rw [← pow_mul, mul_comm e n, pow_mul, hr, ← map_pow, ← map_pow, mul_pow, mul_pow,
      ← map_pow (algebraMap C₁ (GermField N)), ← map_pow (algebraMap C₁ (GermField N)), hb',
      ← zpow_natCast (_ ^ (s : ℤ)), ← zpow_natCast (_ ^ r), ← zpow_mul, ← zpow_mul, hrel]

section Norm

variable [Fintype κ] [Nonempty κ]

variable (V σ) in
/-- The greatest value of the images of a germ under the automorphisms `σⱼ`. -/
noncomputable def germNorm (z : GermField N) : V.germRing.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun j => V.germRing.valuation (germAut (σ j) z)

theorem valuation_le_germNorm (z : GermField N) (j : κ) :
    V.germRing.valuation (germAut (σ j) z) ≤ germNorm V σ z :=
  Finset.le_sup' (fun j => V.germRing.valuation (germAut (σ j) z)) (Finset.mem_univ j)

theorem germNorm_lt_iff {z : GermField N} {r : V.germRing.ValueGroup} :
    germNorm V σ z < r ↔ ∀ j, V.germRing.valuation (germAut (σ j) z) < r := by
  rw [germNorm, Finset.sup'_lt_iff]
  exact ⟨fun h j => h j (Finset.mem_univ j), fun h j _ => h j⟩

theorem exists_germNorm_eq (z : GermField N) :
    ∃ j, germNorm V σ z = V.germRing.valuation (germAut (σ j) z) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j => V.germRing.valuation (germAut (σ j) z)
  exact ⟨j, hj⟩

theorem isNorm_germNorm (h1 : C₁ ≤ germSubfield C₀) (hσ : ∀ j, ∀ c ∈ C₀, σ j c = c) :
    P0086.Tame.IsNorm (V.germRing.valuation.comap (algebraMap C₁ (GermField N)))
      (germNorm V σ) where
  eq_zero z hz := by
    obtain ⟨j, hj⟩ := exists_germNorm_eq (V := V) (σ := σ) z
    rw [hz, eq_comm, map_eq_zero, map_eq_zero_iff _ (germAut (σ j)).injective] at hj
    exact hj
  smul c z := by
    have h2 (j : κ) : V.germRing.valuation (germAut (σ j) (c • z)) =
        V.germRing.valuation (c : GermField N) * V.germRing.valuation (germAut (σ j) z) := by
      rw [Algebra.smul_def, map_mul, map_mul,
        show algebraMap C₁ (GermField N) c = (c : GermField N) from rfl,
        germAut_eq_self (hσ j) (h1 c.2)]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
    · rw [h2]
      exact mul_le_mul_right (valuation_le_germNorm z j) _
    · obtain ⟨j, hj⟩ := exists_germNorm_eq (V := V) (σ := σ) z
      rw [hj]
      exact (h2 j).symm.trans_le (valuation_le_germNorm _ j)
  add_le x y := Finset.sup'_le _ _ fun j _ => by
    rw [map_add]
    refine (V.germRing.valuation.map_add _ _).trans ?_
    exact max_le_max (valuation_le_germNorm x j) (valuation_le_germNorm y j)

/-- The norm has only countably many values on the span of `u`. -/
theorem countable_germNorm [Countable C₀] (ht₀ : V.IsValueTranscendental C₀ t)
    (h0 : C₀.map (constGerm N) ≤ C₁) (h1 : C₁ ≤ germSubfield C₀)
    (hnear : ∀ x ∈ C₁, V.germRing.IsNear (C₀.map (constGerm N)) x)
    (hσ : ∀ j, ∀ c ∈ C₀, σ j c = c) (halg : ∀ j i, IsAlgebraic C₀⟮t⟯ (σ j (u i))) :
    {r | ∃ z ∈ germSpan C₁ u, germNorm V σ z = r}.Countable := by
  let A (q : ℕ × C₀ × ℤ) : Set V.germRing.ValueGroup :=
    {γ | q.1 ≠ 0 ∧ γ ^ q.1 = V.germRing.valuation (constGerm N (q.2.1 * t ^ q.2.2))}
  have hA (q) : (A q).Countable := by
    refine Set.Subsingleton.countable fun γ hγ δ hδ => ?_
    exact (pow_left_inj₀ zero_le zero_le hγ.1).1 (hγ.2.trans hδ.2.symm)
  refine ((Set.countable_singleton 0).union (Set.countable_iUnion hA)).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases hz0 : z = 0
  · left
    rw [hz0]
    exact (isNorm_germNorm h1 hσ).map_zero
  right
  obtain ⟨j, hj⟩ := exists_germNorm_eq (V := V) (σ := σ) z
  have hz' : germAut (σ j) z ≠ 0 := (map_ne_zero_iff _ (germAut (σ j)).injective).2 hz0
  obtain ⟨n, hn, r, c₁, hc₁, hr⟩ := (ht₀.constGerm hnear).exists_hasExponent_pow
    (isAlgebraic_germAut h0 h1 hσ halg hz j) hz'
  obtain ⟨c₀, hc₀, -, hcc⟩ := exists_valuation_eq_constGerm hnear c₁.2
    fun h => hc₁ (Subtype.ext h)
  refine Set.mem_iUnion.2 ⟨(n, ⟨c₀, hc₀⟩, r), hn, ?_⟩
  change germNorm V σ z ^ n = V.germRing.valuation (constGerm N (c₀ * t ^ r))
  rw [hj, hr, map_mul, map_mul (constGerm N), map_mul, map_zpow₀ (constGerm N), ← hcc]
  rfl

end Norm

/-- The family `u` stays linearly independent over the field of germs `C₁`. -/
theorem linearIndependent_constGerm (h1 : C₁ ≤ germSubfield C₀) (hu : LinearIndependent C₀ u) :
    LinearIndependent C₁ fun i => constGerm N (u i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose f hf hcf using fun i => mem_germSubfield_iff.1 (h1 (c i).2)
  let q : (ℕ → N) →+* GermField N :=
    Germ.coeRingHom ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
  have h2 : ((fun k => ∑ i, f i k * u i : ℕ → N) : GermField N) = ((fun _ => 0 : ℕ → N) : _) := by
    refine Eq.trans ?_ hc
    have h3 : ((fun k => ∑ i, f i k * u i : ℕ → N) : GermField N) =
        q (∑ i, f i * fun _ => u i) := by
      refine congrArg q (funext fun k => ?_)
      simp [Finset.sum_apply]
    rw [h3, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Algebra.smul_def, show algebraMap C₁ (GermField N) (c i) = (c i : GermField N)
      from rfl, hcf i]
    rfl
  intro i
  refine Subtype.ext ?_
  rw [hcf i]
  refine Germ.coe_eq.2 ((Germ.coe_eq.1 h2).mono fun k hk => ?_)
  exact congrArg Subtype.val
    (Fintype.linearIndependent_iff.1 hu (fun i => (⟨f i k, hf i k⟩ : C₀)) hk i)

/-- **The count.** Let the greatest values of the elements of the span of `u` have `e`-th powers
with exponents between `0` and `S`, and let `J` be a set of indices such that every valuation
`v ∘ σⱼ` is equal to one with an index in `J`. Then `u` has at most `|J| * (S + 1)` elements. -/
theorem card_le_mul_add_one [Fintype κ] [Nonempty κ] [Countable C₀] [IsAlgClosed C₀] {C : Type*}
    [Field C] [Algebra C N] (hC : ∀ c ∈ C₀, ∃ c' : C, algebraMap C N c' = c)
    (ht : V.IsValueTranscendental C t) (hσ : ∀ j, ∀ c ∈ C₀, σ j c = c)
    (halg : ∀ j i, IsAlgebraic C₀⟮t⟯ (σ j (u i))) (hu : LinearIndependent C₀ u) {e S : ℕ}
    (he : e ≠ 0) (hexp : ∀ y ∈ Submodule.span C₀ (Set.range u), y ≠ 0 → ∀ j₀,
      (∀ j, V.valuation (σ j y) ≤ V.valuation (σ j₀ y)) →
        ∃ s : ℕ, s ≤ S ∧ V.HasExponent C t (V.valuation (σ j₀ y) ^ e) s)
    {J : Finset κ} (hJ : ∀ j, ∃ j' ∈ J, ∀ x, V.valuation (σ j x) = V.valuation (σ j' x)) :
    Fintype.card ι ≤ J.card * (S + 1) := by
  classical
  have ht₀ : V.IsValueTranscendental C₀ t := fun n c hn h => by
    obtain ⟨c', hc'⟩ := hC c c.2
    exact ht n c' hn (h.trans (congrArg _ hc'.symm))
  obtain ⟨C₁, h0, h1, hclosed, hnear, hlim⟩ := exists_subfield_germ V C₀
  have hT := ht₀.constGerm hnear
  have hN := isNorm_germNorm (V := V) h1 hσ
  have hfin : FiniteDimensional C₁ (germSpan C₁ u) :=
    FiniteDimensional.span_of_finite C₁ (Set.finite_range _)
  have hrank : finrank C₁ (germSpan C₁ u) = Fintype.card ι :=
    finrank_span_eq_card (linearIndependent_constGerm h1 hu)
  -- an orthogonal basis of the span over `C₁`
  obtain ⟨f, hfZ, hf⟩ := hN.exists_isOrthogonal (germSpan C₁ u) fun k f hfZ hf y hy => by
    refine hN.exists_forall_le_of_countable (fun a r har => ?_) hf y ?_
    · choose ρ hρ using fun n => V.germRing.valuation_surjective (r n)
      obtain ⟨c, hc, h⟩ := hlim (fun n => a n) ρ (fun n => (a n).2) fun n m hnm => by
        rw [hρ]
        exact har n m hnm
      exact ⟨⟨c, hc⟩, fun n => (h n).trans_eq (hρ n)⟩
    · refine (countable_germNorm (V := V) ht₀ h0 h1 hnear hσ halg).mono ?_
      rintro r ⟨x, hx, rfl⟩
      exact ⟨y - x, Submodule.sub_mem _ hy
        (Submodule.span_le.2 (Set.range_subset_iff.2 hfZ) hx), rfl⟩
  have hsj (a) : ∃ s : ℕ, s ≤ S ∧ V.germRing.HasExponent C₁ (constGerm N t)
      (germNorm V σ (f a) ^ e) s := by
    obtain ⟨j, hj⟩ := exists_germNorm_eq (V := V) (σ := σ) (f a)
    rw [hj]
    exact exists_hasExponent_germSpan hC ht ht₀ h0 h1 hnear hσ halg hexp (hfZ a) (hf.1 a)
      fun j' => hj ▸ valuation_le_germNorm _ j'
  choose s hsS hs using hsj
  by_contra! hlt
  -- many vectors of the basis have the same exponent
  obtain ⟨s₀, -, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.univ) (t := Finset.range (S + 1)) (f := s) (n := J.card)
    (fun a _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hsS a)))
    (by rw [Finset.card_range, Finset.card_univ, Fintype.card_fin, hrank, mul_comm]; exact hlt)
  let A := {a : Fin (finrank C₁ (germSpan C₁ u)) // s a = s₀}
  have hcardA : J.card < Fintype.card A := by rwa [Fintype.card_subtype]
  obtain ⟨a₀⟩ : Nonempty A := Fintype.card_pos_iff.1 (Nat.zero_le _ |>.trans_lt hcardA)
  let δ := germNorm V σ (f a₀)
  have hδ : δ ≠ 0 := hN.ne_zero (hf.1 a₀)
  obtain ⟨j₀, hj₀⟩ := exists_germNorm_eq (V := V) (σ := σ) (f a₀)
  let z₀ := germAut (σ j₀) (f a₀)
  have hz₀ : V.germRing.valuation z₀ = δ := hj₀.symm
  have hz₀0 : z₀ ≠ 0 := V.germRing.valuation.ne_zero_iff.1 (hz₀ ▸ hδ)
  -- after multiplication by scalars these vectors have the same value
  have hscal (a : A) : ∃ d : C₁, d ≠ 0 ∧
      V.germRing.valuation (d : GermField N) * germNorm V σ (f a) = δ := by
    obtain ⟨c, hc, h⟩ := hs a
    obtain ⟨c', hc', h'⟩ := hs a₀
    rw [a.2] at h
    rw [a₀.2] at h'
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c' / c) (pos_iff_ne_zero.2 he)
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_pow he] at hd
      exact div_ne_zero hc' hc hd.symm
    refine ⟨d, hd0, (pow_left_inj₀ zero_le zero_le he).1 ?_⟩
    have hd' : (d : GermField N) ^ e * algebraMap C₁ (GermField N) c =
        algebraMap C₁ (GermField N) c' := by
      have h2 : d ^ e * c = c' := by rw [hd, div_mul_cancel₀ _ hc]
      exact congrArg Subtype.val h2
    rw [mul_pow, h, h', ← map_pow, ← map_mul, ← mul_assoc, hd']
  choose d hd0 hd using hscal
  -- the leading coefficients
  have hquot (a : A) (j : κ) : ∃ b : C₁, V.germRing.valuation
      (germAut (σ j) (d a • f a) / z₀ - algebraMap C₁ (GermField N) b) < 1 := by
    have h2 : V.germRing.valuation (germAut (σ j) (d a • f a)) ≤ δ := by
      refine (valuation_le_germNorm _ j).trans_eq ?_
      rw [hN.smul]
      exact hd a
    refine hT.exists_valuation_sub_lt_one_of_isAlgebraic ?_ ?_
    · rw [div_eq_mul_inv]
      exact (isAlgebraic_germAut h0 h1 hσ halg (Submodule.smul_mem _ _ (hfZ a)) j).mul
        (isAlgebraic_germAut h0 h1 hσ halg (hfZ a₀) j₀).inv
    · rw [← V.germRing.valuation_le_one_iff, map_div₀, hz₀]
      exact (div_le_one₀ (pos_iff_ne_zero.2 hδ)).2 h2
  choose b hb using hquot
  let O : ValuationSubring C₁ := V.germRing.comap (algebraMap C₁ (GermField N))
  have hbO (a : A) (j : κ) : b a j ∈ O := by
    have h2 : V.germRing.valuation (germAut (σ j) (d a • f a) / z₀) ≤ 1 := by
      rw [map_div₀, hz₀, div_le_one₀ (pos_iff_ne_zero.2 hδ)]
      refine (valuation_le_germNorm _ j).trans_eq ?_
      rw [hN.smul]
      exact hd a
    have h3 := V.germRing.toSubring.sub_mem ((V.germRing.valuation_le_one_iff _).1 h2)
      ((V.germRing.valuation_le_one_iff _).1 (hb a j).le)
    rwa [sub_sub_cancel] at h3
  -- they are linearly dependent
  let w (a : A) (j : J) : ResidueField O := residue O ⟨b a j, hbO a j⟩
  have hw : ¬ LinearIndependent (ResidueField O) w := fun h => by
    have h2 := h.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    omega
  obtain ⟨g, hg, a₁, ha₁⟩ := Fintype.not_linearIndependent_iff.1 hw
  choose l hl using fun a => residue_surjective (R := O) (g a)
  let y := ∑ a : A, ((l a : C₁) * d a) • f a
  -- the combination has a smaller value
  have hupper : germNorm V σ y < δ := by
    refine germNorm_lt_iff.2 fun j => ?_
    obtain ⟨j', hj', hjj'⟩ := hJ j
    rw [valuation_germAut_eq hjj']
    have h3 : germAut (σ j') y = z₀ * (∑ a : A, algebraMap C₁ (GermField N) (l a) *
        (germAut (σ j') (d a • f a) / z₀ - algebraMap C₁ (GermField N) (b a j')) +
        algebraMap C₁ (GermField N) (∑ a : A, (l a : C₁) * b a j')) := by
      rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul, Algebra.smul_def (l a : C₁), map_mul, map_mul,
        show algebraMap C₁ (GermField N) (l a) = ((l a : C₁) : GermField N) from rfl,
        germAut_eq_self (hσ j') (h1 (l a : C₁).2)]
      field_simp
      ring
    rw [h3, map_mul, hz₀]
    refine mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hδ) (Valuation.map_add_lt _ ?_ ?_)
    · refine Valuation.map_sum_lt _ one_ne_zero fun a _ => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le
        ((V.germRing.valuation_le_one_iff _).2 (l a).2)).trans_lt (hb a j')
    · have h4 : residue O (∑ a : A, l a * ⟨b a j', hbO a j'⟩) = 0 := by
        rw [map_sum]
        have h5 := congrFun hg ⟨j', hj'⟩
        rw [Finset.sum_apply] at h5
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h5
        rw [map_mul, hl]
        rfl
      rw [residue_eq_zero_iff, valuation_lt_one_iff, ← map_one O.valuation,
        ← valuation_algebraMap_lt_iff (rfl : V.germRing.comap _ = O), map_one, map_one] at h4
      simpa using h4
  -- this contradicts orthogonality
  have hlower : δ ≤ germNorm V σ y := by
    have h2 := (hf.comp Subtype.val_injective).2 (fun a : A => (l a : C₁) * d a) a₁
    refine le_trans ?_ h2
    have h3 : V.germRing.valuation (algebraMap C₁ (GermField N) (l a₁)) = 1 := by
      refine le_antisymm ((V.germRing.valuation_le_one_iff _).2 (l a₁).2) (not_lt.1 fun h => ha₁ ?_)
      rw [← hl, residue_eq_zero_iff, valuation_lt_one_iff, ← map_one O.valuation,
        ← valuation_algebraMap_lt_iff (rfl : V.germRing.comap _ = O), map_one, map_one]
      exact h
    rw [Valuation.comap_apply, map_mul, map_mul, h3, one_mul]
    exact (hd a₁).ge
  exact absurd hupper (not_lt.2 hlower)

end ValuationSubring
