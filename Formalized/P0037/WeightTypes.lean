module

public import Formalized.P0037.Multiplicative

/-!
# Weight of the generic type

Finite tuples and finite families suffice in the definition of finite weight. We show
the equivalent bound for families of arbitrary sets. We also show that the weight bound
is preserved by conjugacy and nonforking extension in either direction, and in particular
that the choice of generic realization and small base is immaterial.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {C D A : Set K}

/-- The uniform bound may equivalently be required for arbitrary families of arbitrary
sets of real elements. We express the cardinal inequality by an injection. -/
theorem finiteWeight_iff :
    FiniteWeight L κ C A ↔ ∃ d : ℕ, ∀ B : Set K, SmallerThan κ B → C ⊆ B →
      L.ForkIndep C A B → ∀ (ι : Type w') (b : ι → Set K), L.IndepFam B b →
      (∀ i, ¬ L.ForkIndep B A (b i)) → Nonempty (ι ↪ Fin d) := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun B hB hs ha ι b hi hf => ?_⟩
    have hw (i) : ∃ t ⊆ b i, t.Finite ∧ ¬ L.ForkIndep B A t := by
      by_contra! h
      exact hf i (.of_forall_finite_right h)
    choose t ht ht' hdep using hw
    have hbound (n : ℕ) (e : Fin n ↪ ι) : n ≤ d :=
      hd B hB hs ha n (t ∘ e) (fun i => ht' _) ((hi.mono ht).comp_injective e.injective)
        (fun i => hdep _)
    rcases finite_or_infinite ι with h | h
    · let := Fintype.ofFinite ι
      exact Function.Embedding.nonempty_of_card_le
        (by rw [Fintype.card_fin]; exact hbound _ (Fintype.equivFin ι).symm.toEmbedding)
    exact (Nat.not_succ_le_self _ (hbound _ (Fin.valEmbedding.trans
      (Infinite.natEmbedding ι)))).elim
  rintro ⟨d, hd⟩
  refine ⟨d, fun B hB hs ha n b _ hi hf => ?_⟩
  let e : ULift.{w'} (Fin n) ≃ Fin n := _root_.Equiv.ulift
  obtain ⟨g⟩ := hd B hB hs ha _ (b ∘ e) (hi.comp_injective e.injective) (fun i => hf _)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (e.symm.toEmbedding.trans g)

variable (L κ) in
/-- The cardinalities of small independent families of finite tuples over a nonforking
extension base, each tuple forking with a fixed realization. -/
def weightSpectrum (C A : Set K) : Set Cardinal.{w} :=
  {μ | ∃ B : Set K, SmallerThan κ B ∧ C ⊆ B ∧ L.ForkIndep C A B ∧
    ∃ (ι : Type w) (b : ι → Set K), SmallerThan κ ι ∧ #ι = μ ∧ (∀ i, (b i).Finite) ∧
      L.IndepFam B b ∧ ∀ i, ¬ L.ForkIndep B A (b i)}

variable (L κ) in
/-- The weight of the type of a tuple with entries `A` over `C`. Conjugating the family
and base allows the chosen realization to stay fixed. -/
noncomputable def typeWeight (C A : Set K) : Cardinal.{w} :=
  sSup (weightSpectrum L κ C A)

theorem weightSpectrum_bddAbove : BddAbove (weightSpectrum L κ C A) := by
  refine ⟨κ, ?_⟩
  rintro μ ⟨_, _, _, _, ι, _, _, rfl, _⟩
  exact (SmallerThan.mk_lt κ ι).le

/-- The supremum in the cardinal definition is finite exactly when there is a uniform
bound for finite families. -/
theorem typeWeight_lt_aleph0 [RegularUncountable κ] :
    typeWeight L κ C A < ℵ₀ ↔ FiniteWeight L κ C A := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := lt_aleph0.1 h
    refine ⟨d, fun B hB hs ha n b hb hi hf => ?_⟩
    let e : ULift.{w} (Fin n) ≃ Fin n := _root_.Equiv.ulift
    have hm : #(ULift.{w} (Fin n)) ∈ weightSpectrum L κ C A :=
      ⟨B, hB, hs, ha, _, b ∘ e, inferInstance, rfl, fun i => hb _, hi.comp_injective e.injective,
        fun i => hf _⟩
    have hle : #(ULift.{w} (Fin n)) ≤ typeWeight L κ C A :=
      le_csSup weightSpectrum_bddAbove hm
    simpa [hd] using hle
  intro h
  obtain ⟨d, hd⟩ := finiteWeight_iff.{u, v, w, w}.1 h
  refine lt_of_le_of_lt (csSup_le' ?_) (natCast_lt_aleph0 (n := d))
  rintro μ ⟨B, hB, hs, ha, ι, b, _, rfl, _, hi, hf⟩
  obtain ⟨e⟩ := hd B hB hs ha ι b hi hf
  simpa using lift_mk_le_lift_mk_of_injective e.injective

private theorem weightSpectrum_image_subset (σ : K ≃[L] K) :
    weightSpectrum L κ C A ⊆ weightSpectrum L κ (σ '' C) (σ '' A) := by
  rintro μ ⟨B, _, hs, ha, ι, b, hι, rfl, hb, hi, hf⟩
  refine ⟨σ '' B, inferInstance, image_mono hs, ha.image forkSmall_isInvariant σ, ι,
    fun i => σ '' b i, hι, rfl, fun i => (hb i).image σ, hi.image_base σ, ?_⟩
  intro i he
  apply hf i
  simpa only [Language.Equiv.symm_image_image] using he.image forkSmall_isInvariant σ.symm

/-- Weight depends only on the type. -/
theorem typeWeight_image (σ : K ≃[L] K) :
    typeWeight L κ (σ '' C) (σ '' A) = typeWeight L κ C A := by
  apply congrArg sSup
  apply le_antisymm _ (weightSpectrum_image_subset σ)
  simpa only [Language.Equiv.symm_image_image] using
    (weightSpectrum_image_subset (κ := κ) (C := σ '' C) (A := σ '' A) σ.symm)

/-- Conjugates have the same finite-weight property. -/
theorem FiniteWeight.image (hw : FiniteWeight L κ C A) (σ : K ≃[L] K) :
    FiniteWeight L κ (σ '' C) (σ '' A) := by
  obtain ⟨d, hd⟩ := hw
  refine ⟨d, fun B hB hs ha n b hb hi hf => ?_⟩
  have hs' : C ⊆ σ.symm '' B := by
    simpa using image_mono (f := σ.symm) hs
  have ha' : L.ForkIndep C A (σ.symm '' B) := by
    simpa only [Language.Equiv.symm_image_image] using ha.image forkSmall_isInvariant σ.symm
  apply hd (σ.symm '' B) inferInstance hs' ha' n _
    (fun i => (hb i).image σ.symm) (hi.image_base σ.symm)
  intro i he
  apply hf i
  simpa only [Language.Equiv.image_symm_image] using he.image forkSmall_isInvariant σ

section Stable

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
  [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ A]

/-- A family over the smaller base also witnesses the same cardinal bound after adjoining
an independent copy of the extension parameters over the tuple. -/
private theorem weightSpectrum_subset_extension (hs : C ⊆ D) (hi : L.ForkIndep C A D) :
    weightSpectrum L κ C A ⊆ weightSpectrum L κ D A := by
  rintro μ ⟨B, _, hcb, ha, ι, b, hι, rfl, hb, hj, hf⟩
  have hfin (i) := (hb i).to_subtype
  obtain ⟨σ, hσ, he⟩ := exists_fixes_forkIndep L (C ∪ A) D (B ∪ ⋃ i, b i)
  have hσc := hσ.mono (subset_union_left (s := C))
  have hi' : L.ForkIndep C A (σ '' D) := by
    simpa only [hσ.image_eq_of_subset subset_union_right] using
      hi.image_of_fixes forkSmall_isInvariant hσc
  have hcs : C ⊆ σ '' D := hσc.image_eq.symm.subset.trans (image_mono hs)
  have h₁ : L.ForkIndep (σ '' D) A (B ∪ σ '' D) := by indep only [hi', he, ha, hcs]
  have h₂ : L.ForkIndep B (⋃ i, b i) (σ '' D) := by indep only [hi', he, hcb]
  have h₃ : L.ForkIndep B A (σ '' D) := by indep only [hi', he, hcb]
  have hbase : D ⊆ σ.symm '' (B ∪ σ '' D) := by
    rw [image_union, Language.Equiv.symm_image_image]
    exact subset_union_right
  have h₁' : L.ForkIndep D A (σ.symm '' (B ∪ σ '' D)) := by
    simpa only [Language.Equiv.symm_image_image, hσ.symm.image_eq_of_subset subset_union_right]
      using h₁.image forkSmall_isInvariant σ.symm
  refine ⟨σ.symm '' (B ∪ σ '' D), inferInstance, hbase, h₁', ι, fun i => σ.symm '' b i, hι,
    rfl, fun i => (hb i).image σ.symm, (hj.ascend h₂).image_base σ.symm, ?_⟩
  intro i h'
  have h'' : L.ForkIndep (B ∪ σ '' D) A (b i) := by
    simpa only [Language.Equiv.image_symm_image, hσ.image_eq_of_subset subset_union_right]
      using h'.image forkSmall_isInvariant σ
  exact hf i (by indep only [h₃, h''])

/-- Nonforking extensions preserve weight. -/
theorem typeWeight_extension (hs : C ⊆ D) (hi : L.ForkIndep C A D) :
    typeWeight L κ D A = typeWeight L κ C A := by
  apply congrArg sSup
  apply le_antisymm _ (weightSpectrum_subset_extension hs hi)
  rintro μ ⟨B, hB, hdb, ha, hb⟩
  exact ⟨B, hB, hs.trans hdb, by indep only [hi, ha, hs, hdb], hb⟩

/-- Pass a finite weight bound to a nonforking extension. -/
theorem FiniteWeight.extend (hw : FiniteWeight L κ C A) (hs : C ⊆ D)
    (hi : L.ForkIndep C A D) : FiniteWeight L κ D A := by
  rwa [← typeWeight_lt_aleph0, typeWeight_extension hs hi, typeWeight_lt_aleph0]

/-- The converse direction for nonforking restrictions. -/
theorem FiniteWeight.restrict (hw : FiniteWeight L κ D A) (hs : C ⊆ D)
    (hi : L.ForkIndep C A D) : FiniteWeight L κ C A := by
  rwa [← typeWeight_lt_aleph0, ← typeWeight_extension hs hi, typeWeight_lt_aleph0]

variable [Field K] [FieldStructure L K] [Infinite K] {x y : K}

/-- All additive generics have the same weight, even over different small bases. -/
theorem Generic.typeWeight_eq (ht : (L.completeTheory K).IsStable)
    (hx : Generic L C x) (hy : Generic L D y) :
    typeWeight L κ C {x} = typeWeight L κ D {y} := by
  obtain ⟨σ, hσ, hi⟩ := exists_fixes_forkIndep L C {x} (C ∪ D)
  obtain ⟨τ, hτ, hj⟩ := exists_fixes_forkIndep L D {y} (C ∪ D)
  rw [image_singleton] at hi hj
  have hx' := (hx.image hσ).extend subset_union_left hi
  have hy' := (hy.image hτ).extend subset_union_right hj
  obtain ⟨ρ, hρ, he⟩ := hx'.unique ht hy'
  rw [← typeWeight_image (C := C) (A := {x}) σ, hσ.image_eq, image_singleton,
    ← typeWeight_image (C := D) (A := {y}) τ, hτ.image_eq, image_singleton,
    ← typeWeight_extension subset_union_left hi, ← typeWeight_extension subset_union_right hj,
    ← typeWeight_image (C := C ∪ D) (A := {σ x}) ρ, hρ.image_eq, image_singleton, he]

/-- Transfer finite weight of the additive generic to any other realization over
any small base. -/
theorem Generic.transfer_weight (ht : (L.completeTheory K).IsStable)
    (hx : Generic L C x) (hy : Generic L D y) (hw : FiniteWeight L κ C {x}) :
    FiniteWeight L κ D {y} := by
  rwa [← typeWeight_lt_aleph0, ← hx.typeWeight_eq ht hy, typeWeight_lt_aleph0]

section Base

omit [Field K] [FieldStructure L K] [Infinite K] [SmallerThan κ D]

/-- To move the forking test down to the original base, enlarge each witness by
finitely many parameters from the extension base. -/
private theorem witnesses_iff_original_base {B : Set K} [SmallerThan κ B]
    (hs : C ⊆ B) (ha : L.ForkIndep C A B) {ι : Type w'} [SmallerThan κ ι] :
    (∃ b : ι → Set K, (∀ i, (b i).Finite) ∧ L.IndepFam B b ∧
      ∀ i, ¬ L.ForkIndep B A (b i)) ↔
    ∃ b : ι → Set K, (∀ i, (b i).Finite) ∧ L.IndepFam B b ∧
      ∀ i, ¬ L.ForkIndep C A (b i) := by
  symm
  constructor
  · rintro ⟨b, hb, hi, hf⟩
    refine ⟨b, hb, hi, fun i h => ?_⟩
    have := (hb i).to_subtype
    exact hf i (by indep only [ha, h, hs])
  rintro ⟨b, hb, hi, hf⟩
  have hw (i) : ∃ c ⊆ B ∪ b i, c.Finite ∧ ¬ L.ForkIndep C A c := by
    by_contra! h
    have := (hb i).to_subtype
    have h' : L.ForkIndep C A (B ∪ b i) := .of_forall_finite_right h
    exact hf i (by indep only [hs, h'])
  choose c hc hc' hdep using hw
  refine ⟨c, hc', ?_, hdep⟩
  have hsub (s : Set ι) : (⋃ i ∈ s, c i) ⊆ B ∪ ⋃ i ∈ s, b i := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact (hc i hx).imp_right fun h => mem_iUnion₂.2 ⟨i, hi, h⟩
  have hsmall (i) := (hb i).to_subtype
  have hsmall' (i) := (hc' i).to_subtype
  intro s t hst
  have hind : L.ForkIndep B (⋃ i ∈ t, b i) (⋃ i ∈ s, c i) :=
    (hi s t hst).symm.mono Subset.rfl (hsub s)
  exact hind.symm.mono Subset.rfl (hsub t)

/-- The supremum is unchanged if the forking test uses the original base `C`, as
printed in Definition 0.1 of Krupiński and Pillay. -/
theorem typeWeight_eq_original_base :
    typeWeight L κ C A =
      sSup {μ | ∃ B : Set K, SmallerThan κ B ∧ C ⊆ B ∧ L.ForkIndep C A B ∧
        ∃ (ι : Type w) (b : ι → Set K), SmallerThan κ ι ∧ #ι = μ ∧ (∀ i, (b i).Finite) ∧
          L.IndepFam B b ∧ ∀ i, ¬ L.ForkIndep C A (b i)} := by
  apply congrArg sSup
  ext μ
  constructor
  · rintro ⟨B, hB, hs, ha, ι, b, hι, hμ, hb⟩
    obtain ⟨c, hc⟩ := (witnesses_iff_original_base hs ha).1 ⟨b, hb⟩
    exact ⟨B, hB, hs, ha, ι, c, hι, hμ, hc⟩
  rintro ⟨B, hB, hs, ha, ι, b, hι, hμ, hb⟩
  obtain ⟨c, hc⟩ := (witnesses_iff_original_base hs ha).2 ⟨b, hb⟩
  exact ⟨B, hB, hs, ha, ι, c, hι, hμ, hc⟩

/-- Equivalence of the two conventions for finite weight. -/
theorem finiteWeight_iff_original_base :
    FiniteWeight L κ C A ↔ ∃ d : ℕ, ∀ B : Set K, SmallerThan κ B → C ⊆ B →
      L.ForkIndep C A B → ∀ n : ℕ, ∀ b : Fin n → Set K, (∀ i, (b i).Finite) →
      L.IndepFam B b → (∀ i, ¬ L.ForkIndep C A (b i)) → n ≤ d := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun B hB hs ha n b hb hi hf => ?_⟩
    obtain ⟨c, hc, hc', hc''⟩ := (witnesses_iff_original_base hs ha).2 ⟨b, hb, hi, hf⟩
    exact hd B hB hs ha n c hc hc' hc''
  rintro ⟨d, hd⟩
  refine ⟨d, fun B hB hs ha n b hb hi hf => ?_⟩
  obtain ⟨c, hc, hc', hc''⟩ := (witnesses_iff_original_base hs ha).1 ⟨b, hb, hi, hf⟩
  exact hd B hB hs ha n c hc hc' hc''

end Base

end Stable

/-- The weight of the generic type of a field. In a monster model of an infinite stable
field this supremum is over a singleton. -/
noncomputable def fieldWeight (L : Language.{u, v}) (κ : Cardinal.{w}) (K : Type w)
    [Field K] [L.Structure K] : Cardinal.{w} :=
  sSup {μ | ∃ x : K, FormulaGeneric L ∅ x ∧ typeWeight L κ ∅ {x} = μ}

variable [BigMonster L κ K] [RegularUncountable κ] [Field K] [FirstOrder.Ring.CompatibleRing K]
  [Infinite K]

/-- Compute the weight of the field with any realization of the generic type over any
small parameter set. -/
theorem fieldWeight_eq [SmallerThan κ C] (φ : Language.ring →ᴸ L) [φ.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) {x : K} (hx : FormulaGeneric L C x) :
    fieldWeight L κ K = typeWeight L κ C {x} := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion φ
  obtain ⟨y, hy⟩ := exists_generic (C := ∅) φ ht
  have he : {μ | ∃ z : K, FormulaGeneric L ∅ z ∧ typeWeight L κ ∅ {z} = μ} =
      {typeWeight L κ C {x}} := by
    ext μ
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hz.generic φ ht).typeWeight_eq ht (hx.generic φ ht)
    rintro rfl
    exact ⟨y, hy.formulaGeneric φ ht, hy.typeWeight_eq ht (hx.generic φ ht)⟩
  rw [fieldWeight, he, csSup_singleton]

/-- The cardinal inequality in Conjecture 0.3 is the finite weight condition on
one generic. -/
theorem fieldWeight_lt_aleph0 (φ : Language.ring →ᴸ L) [φ.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) :
    fieldWeight L κ K < ℵ₀ ↔ ∃ a : K, FormulaGeneric L ∅ a ∧ FiniteWeight L κ ∅ {a} := by
  constructor
  · intro hw
    obtain ⟨a, ha⟩ := exists_generic (C := ∅) φ ht
    have h := ha.formulaGeneric φ ht
    refine ⟨a, h, ?_⟩
    rwa [fieldWeight_eq φ ht h, typeWeight_lt_aleph0] at hw
  rintro ⟨a, ha, hw⟩
  rwa [fieldWeight_eq φ ht ha, typeWeight_lt_aleph0]

/-- The field generic always has positive weight. It forks with itself since otherwise
one could send it to its double while fixing it. -/
theorem one_le_fieldWeight (φ : Language.ring →ᴸ L) [φ.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) : 1 ≤ fieldWeight L κ K := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion φ
  obtain ⟨x, hx⟩ := exists_generic (C := ∅) φ ht
  have hf : ¬ L.ForkIndep ∅ {x} {x} := by
    intro h
    obtain ⟨σ, hσ, he⟩ := hx.translate_set ht h (show x ∈ {x} from rfl)
    rw [hσ _ (.inr rfl)] at he
    exact hx.ne_zero ht (add_left_cancel (he.symm.trans (add_zero x).symm))
  have hi : L.IndepFam ∅ (fun _ : PUnit.{w+1} => {x}) := by
    intro s t hst
    rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
    · rw [hs, biUnion_empty]
      exact forkIndep_of_subset Subset.rfl _
    have he : t = ∅ := eq_empty_of_forall_notMem fun j hj =>
      Set.disjoint_left.1 hst hi (Subsingleton.elim j i ▸ hj)
    rw [he, biUnion_empty]
    exact (forkIndep_of_subset Subset.rfl _).symm
  have hm : #PUnit.{w+1} ∈ weightSpectrum L κ ∅ {x} :=
    ⟨∅, inferInstance, Subset.rfl, (forkIndep_of_subset Subset.rfl _).symm,
      _, _, inferInstance, rfl, fun _ => finite_singleton x, hi, fun _ => hf⟩
  rw [fieldWeight_eq φ ht (hx.formulaGeneric φ ht), ← mk_punit]
  exact le_csSup weightSpectrum_bddAbove hm

end P0037
