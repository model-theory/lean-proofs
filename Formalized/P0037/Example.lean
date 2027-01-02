module

public import Formalized.P0037.Monster
public import Formalized.P0037.WeightTypes
public import Formalized.Common.Simple.OrbitRank
public import Formalized.Common.ACFStable
import Formalized.Common.Monster.Size

/-!
# Nonvacuity of the finite-weight hypothesis

Pure algebraically closed fields provide examples in every characteristic. In a
monster model there is just one orbit outside the algebraic closure of a small set.
Hence singletons have rank at most one. This bounds their weight by one as well, so
the field generic has weight exactly one.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set

namespace P0037

/-- Two independent forking witnesses would give two consecutive forking extensions. -/
theorem typeWeight_le_one_of_rank {L : Language.{u, v}} {K : Type w} [L.Structure K]
    {κ : Cardinal.{w}} [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
    {C A : Set K} [SmallerThan κ C] [SmallerThan κ A] (h : ¬ L.ForkRankGE κ 2 A C) :
    typeWeight L κ C A ≤ 1 := by
  refine csSup_le' ?_
  rintro μ ⟨B, hB, hs, _, ι, b, _, rfl, hb, hi, hf⟩
  refine Cardinal.le_one_iff_subsingleton.2 ⟨fun i j => ?_⟩
  by_contra hne
  have h₁ := (hb i).to_subtype
  have h₂ := (hb j).to_subtype
  have hij : L.ForkIndep B (b i) (b j) :=
    hi.forkIndep (s := {i}) (t := {j}) (by simpa using hne) (by simp)
      (by simp)
  refine h ⟨B ∪ b i, inferInstance, hs.trans subset_union_left, fun h' => hf i ?_,
    B ∪ b i ∪ b j, inferInstance, subset_union_left, fun h' => hf j ?_, trivial⟩
  · indep only [hs, h']
  indep only [hij, h']

/-- A tuple of rank at most one has finite weight. -/
theorem finiteWeight_of_rank {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
    [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
    {C A : Set K} [SmallerThan κ C] [SmallerThan κ A] (h : ¬ L.ForkRankGE κ 2 A C) :
    FiniteWeight L κ C A :=
  typeWeight_lt_aleph0.1 ((typeWeight_le_one_of_rank h).trans_lt one_lt_aleph0)

variable {K : Type w} [Field K] [CompatibleRing K] [IsAlgClosed K]

/-- An algebraically closed field is stable in the pure ring language. -/
theorem acf_stable (K : Type w) [Field K] [CompatibleRing K] [IsAlgClosed K] :
    (Language.ring.completeTheory K).IsStable := by
  obtain ⟨p, _⟩ := CharP.exists K
  have h : Theory.ACF p ⊆ Language.ring.completeTheory K :=
    Theory.model_iff_subset_completeTheory.1 inferInstance
  rintro n m φ ⟨M, _, _, hm, hφ⟩
  exact FirstOrder.Field.isStable_ACF p n m φ ⟨M, inferInstance, inferInstance, hm.mono h, hφ⟩

variable {κ : Cardinal.{w}} [BigMonster Language.ring κ K] [RegularUncountable κ]

include κ

/-- Transcendentals over the same algebraically closed base have the same type. -/
private theorem acf_conjugates {B : Set K}
    [SmallerThan κ (Language.ring.acl K B)] {x y : K}
    (hx : x ∉ Language.ring.acl K B) (hy : y ∉ Language.ring.acl K B) :
    ∃ σ : K ≃[Language.ring] K, σ.Fixes (Language.ring.acl K B) ∧ σ x = y := by
  have h : Language.ring.ConjOver (Language.ring.acl K B)
      (fun _ : Unit => x) (fun _ => y) := by
    refine conjOver_of_forall_realize fun n m φ f b hb hφ => ?_
    refine (FirstOrder.Field.realize_iff_of_forall_aeval_eq_zero_iff ?_ φ).1 hφ
    intro P
    let R := FirstOrder.Field.aclSubfield B
    let s : Fin n ⊕ Fin m → Polynomial R :=
      Sum.elim (fun _ => Polynomial.X) (fun j => Polynomial.C ⟨b j, hb j⟩)
    let q := MvPolynomial.aeval s P
    have he (a : K) (ha : a ∉ Language.ring.acl K B) :
        MvPolynomial.aeval (Sum.elim (fun _ : Fin n => a) b) P = 0 ↔ q = 0 := by
      have hs : (fun i => (Polynomial.aeval a).toRingHom (s i)) = Sum.elim (fun _ => a) b := by
        funext i
        cases i with
        | inl _ => exact Polynomial.aeval_X a
        | inr j => exact Polynomial.aeval_C a (⟨b j, hb j⟩ : R)
      rw [← hs, FirstOrder.Field.aeval_ringHom_comp (Polynomial.aeval a).toRingHom s P]
      exact ⟨fun h => by_contra fun hn => ha (FirstOrder.Field.mem_acl_of_aeval_eq_zero
        (fun r : R => r.property) (Polynomial.map_ne_zero hn) h),
        fun h => by change Polynomial.aeval a q = 0; rw [h, map_zero]⟩
    exact (he x hx).trans (he y hy).symm
  obtain ⟨σ, hσ, he⟩ := h
  exact ⟨σ, hσ, congr_fun he ()⟩

/-- Singletons in a pure algebraically closed field have weight at most one. -/
theorem acf_typeWeight_le_one (C : Set K) [SmallerThan κ C] (x : K) :
    typeWeight Language.ring κ C {x} ≤ 1 := by
  have : IsSimpleIn Language.ring K := ⟨(acf_stable K).isSimple⟩
  apply typeWeight_le_one_of_rank
  refine not_forkRankGE_two_of_orbits (X := univ) (fun _ _ _ _ => mem_univ _) ?_ ?_
    (mem_univ x)
  · intro B hB
    have h := (BigMonster.isSaturated (L := Language.ring) (𝕄 := K)).le_mk
      RegularUncountable.aleph0_lt.le
    by_contra! h'
    have h₁ : B = Set.univ := eq_univ_of_forall fun x => h' _ (mem_univ x)
    have h₂ := SmallerThan.mk_lt κ B
    rw [h₁, mk_univ] at h₂
    exact h.not_gt h₂
  intro B hB
  have : SmallerThan κ (Language.ring.acl K B) :=
    .of_mk_lt (mk_acl_lt RegularUncountable.aleph0_lt (BigMonster.card_lt K)
      (SmallerThan.mk_lt κ B))
  exact ⟨_, this, (Language.ring.acl K).le_closure B, fun _ _ _ _ hx hy => acf_conjugates hx hy⟩

/-- Every singleton in a pure algebraically closed field has finite weight. -/
theorem acf_finiteWeight (C : Set K) [SmallerThan κ C] (x : K) :
    FiniteWeight Language.ring κ C {x} :=
  typeWeight_lt_aleph0.1 ((acf_typeWeight_le_one C x).trans_lt one_lt_aleph0)

/-- The weight of a pure algebraically closed monster field is exactly one. -/
theorem acf_fieldWeight : fieldWeight Language.ring κ K = 1 := by
  have ht := acf_stable K
  obtain ⟨a, ha⟩ := exists_generic (C := ∅) (LHom.id _) ht
  refine le_antisymm ?_ (one_le_fieldWeight (LHom.id _) ht)
  rw [fieldWeight_eq (LHom.id _) ht (ha.formulaGeneric (LHom.id _) ht)]
  exact acf_typeWeight_le_one _ _

omit κ [BigMonster Language.ring κ K] [RegularUncountable κ] in
/-- A monster extension of an algebraically closed field satisfies all hypotheses,
including the usual finite-cover form of genericity and finite weight. -/
theorem acf_weight_example (k : Type w) [Field k] [CompatibleRing k] [IsAlgClosed k] :
    ∃ (F : Type w) (_ : Field F) (_ : CompatibleRing F) (_ : k ↪ₑ[Language.ring] F)
      (μ : Cardinal.{w}), BigMonster Language.ring μ F ∧ RegularUncountable μ ∧
      ∃ a : F, FormulaGeneric Language.ring ∅ a ∧ FiniteWeight Language.ring μ ∅ {a} := by
  let c : Cardinal.{w} := max ℵ₀ #k
  let μ := Order.succ c
  obtain ⟨F, _, ⟨e⟩, hm⟩ := exists_isMonster.{0, 0, w, 0} (L := Language.ring) k μ
  obtain ⟨p, _⟩ := CharP.exists k
  have : F ⊨ Theory.ACF p := (e.theory_model_iff _).1 inferInstance
  let := FirstOrder.Field.fieldOfModelACF p F
  have := FirstOrder.Field.modelField_of_modelACF p F
  let := FirstOrder.Field.compatibleRingOfModelField F
  have := FirstOrder.Field.isAlgClosed_of_model_ACF p F
  have hr : RegularUncountable μ :=
    ⟨isRegular_succ (le_max_left _ _), (le_max_left _ _).trans_lt (Order.lt_succ c)⟩
  have hM : BigMonster Language.ring μ F := by
    refine ⟨hm, ?_⟩
    simpa [FirstOrder.Ring.card_ring] using (ofNat_lt_aleph0 (n := 5)).trans hr.aleph0_lt
  obtain ⟨a, ha⟩ := exists_generic (C := ∅) (LHom.id _) (acf_stable F)
  exact ⟨F, inferInstance, inferInstance, e, μ, hM, hr, a,
    ha.formulaGeneric (LHom.id _) (acf_stable F), acf_finiteWeight ∅ a⟩

end P0037
