module

public import Formalized.P0021.Subsets.Setup
import Formalized.Common.FieldClosure
import Formalized.Common.SaturatedDefinable
import Formalized.Common.ValuedFieldEmbedding
import Formalized.Common.ValuedFieldQE
import Formalized.P0021.Subsets.ExtensionPoints
import Formalized.P0021.Subsets.PlaneFamilies
import Formalized.P0021.Subsets.SameType

/-!
# The extension to a saturated valued field

Let `K₀` be an algebraically closed field with a nontrivial valuation, and let `M₀` be a strongly
minimal structure that is not locally modular and whose universe is a definable subset of a power of
`K₀`, with relations that are definable in `K₀`. In this file we construct a saturated elementary
extension `K` of `K₀` and an elementary extension `M` of `M₀`, for the language of all definable
relations of `M₀`, whose elements are points of a power of `K` as in `P0021.BigPair`
(`P0021.exists_bigPair`). The theorem `P0021.exists_bigPair_over` describes moreover the embeddings
of `K₀` in `K` and of `M₀` in `M`.

* The structure `M` is defined in `K` by the same formulas as `M₀` in `K₀`
  (`P0021.exists_definable_extension_points`), so its relations are definable over the image `E` of
  `K₀`.
* Every element of `M₀` is definable without parameters in the new language, so infinitely many
  elements of `M` are algebraic over the empty set.
* The coordinates of the elements of `M` that are algebraic over a small set `A` belong to a small
  subfield of `K` (`P0021.emb_mem_of_mem_acl`). But the universe of `M` is an infinite definable set
  in `K`, so it is not small.
* There is an excellent family of plane curves in `M`, because `M₀` is not locally modular
  (`P0021.exists_excellentFamily_of_elementary`).
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti

universe u u' v' w'

namespace P0021

section Closure

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type*} [L'.Structure M] {n : ℕ} {inc : M → Fin n → K} {E E' : Subfield K}

/-- Let `M` be a structure whose elements are points of `K ^ n`, such that the relations of `M` are
definable over the subfield `E`. If the points of `A` have coordinates in the algebraically closed
field `E'` that contains `E`, then the elements of `M` that are algebraic over `A` have coordinates
in `E'`. -/
theorem emb_mem_of_mem_acl [IsAlgClosed E'] (hinc : Function.Injective inc)
    (hE' : ∃ x ∈ E', 1 < v x) (hE : E ≤ E')
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
      valLang.IsDefinableSetOver (E : Set K)
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i j, z (i, j) = inc (x i) j})
    {A : Set M} (hA : ∀ m ∈ A, ∀ i, inc m i ∈ E') {m : M} (hm : m ∈ L'.acl M A) (i : Fin n) :
    inc m i ∈ E' := by
  obtain ⟨D, hD, hfin, hmD⟩ := hm
  -- write `D` as a member of a family that is definable without parameters
  have hD' : L'.IsDefinableSetOver A {y : Fin 1 → M | y 0 ∈ D} :=
    DefinableOver.comp (isDefinableSetOver_iff_definable₁.2 hD) (g := fun y : Fin 1 → M => y 0)
      (by fun_prop)
  obtain ⟨s, c, F, hc, hF, hFc⟩ := hD'.exists_family
  have hF' (x : M) : (fun _ => x) ∈ F c ↔ x ∈ D := by rw [hFc]; rfl
  have hT : L'.IsDefinableSetOver (∅ : Set M) {w : Fin (s + 1) → M |
      (fun _ => w (Fin.last s)) ∈ F fun i => w (Fin.castSucc i)} := by
    change L'.DefinableOver _ fun w : Fin (s + 1) → M =>
      (fun _ => w (Fin.last s)) ∈ F fun i => w (Fin.castSucc i)
    fun_prop
  -- so the image of `D` is definable over `E'`
  have h := (hdef (s + 1) _ hT).mono (show (E : Set K) ⊆ E' from hE)
  have hg : valLang.DefinableOver (E' : Set K) fun (y : Fin n → K) (q : Fin (s + 1) × Fin n) =>
      Fin.lastCases (motive := fun _ => K) (y q.2) (fun i => inc (c i) q.2) q.1 := by
    refine .pi ?_
    rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.lastCases_last]
      fun_prop
    · simp only [Fin.lastCases_castSucc]
      exact .const ((valLang.dcl K).le_closure _ (hA _ (hc i) j))
  refine mem_of_finite hE' (S := inc '' D) ?_ (hfin.image inc) (mem_image_of_mem inc hmD) i
  refine (congrArg (valLang.DefinableOver (E' : Set K)) (funext fun y => propext ?_)).mp
    (DefinableOver.comp h hg)
  constructor
  · rintro ⟨w, hw, h₁⟩
    have h₂ : (fun i => w (Fin.castSucc i)) = c := funext fun i => hinc (funext fun j => by
      simpa using (h₁ (Fin.castSucc i) j).symm)
    refine ⟨w (Fin.last s), (hF' _).1 (h₂ ▸ hw), funext fun j => ?_⟩
    simpa using (h₁ (Fin.last s) j).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Fin.snoc c x, by simpa using (hF' x).2 hx, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end Closure

/-- **The extension, with the embeddings.** Let `K₀` be an algebraically closed field with a
nontrivial valuation, and let `M₀` be a strongly minimal structure that is not locally modular and
whose elements are represented by points of `K₀ ^ n`, by means of an injective map `inc₀` such that
the images of the relations of `M₀` are definable in `K₀`. Then there are an elementary extension
`K` of `K₀` and an elementary extension `M` of `M₀`, in the language of all definable relations of
`M₀`, that is a structure on a set of points of `K ^ n` as in `P0021.BigPair`. The embedding `j` of
`K₀` in `K` is a homomorphism, its image is the small subfield `E`, the points of `M₀` are also the
points of `M`, and every point of `M` that comes from `K₀` is a point of `M₀`. -/
theorem exists_bigPair_over {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [ValuedField K₀]
    {L' : Language.{u', v'}} {M₀ : Type w'} [L'.Structure M₀] (hM : L'.IsStronglyMinimal M₀)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M₀) {n : ℕ} {inc₀ : M₀ → Fin n → K₀}
    (hinc₀ : Function.Injective inc₀)
    (hdef₀ : ∀ (k : ℕ) (S : Set (Fin k → M₀)), L'.IsDefinableSetOver (univ : Set M₀) S →
      valLang.IsDefinableSetOver (univ : Set K₀)
        {z : Fin k × Fin n → K₀ | ∃ x ∈ S, ∀ i l, z (i, l) = inc₀ (x i) l}) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : ValuedField K) (κ : Cardinal.{u})
      (M : Type u) (_ : (definableRel L' M₀).Structure M) (j : K₀ ↪ₑ[valLang] K)
      (jM : M₀ ↪ₑ[definableRel L' M₀] M) (BP : BigPair K κ (definableRel L' M₀) M n),
      (∀ x y, j (x + y) = j x + j y) ∧ (∀ x y, j (x * y) = j x * j y) ∧
      (BP.E : Set K) = range j ∧ (∀ x i, BP.emb (jM x) i = j (inc₀ x i)) ∧
      ∀ y : Fin n → K₀, (fun i => j (y i)) ∈ range BP.emb → ∃ x, inc₀ x = y := by
  have hκ₀ : ℵ₀ < Order.succ (max ℵ₀ #K₀) := (le_max_left _ _).trans_lt (Order.lt_succ _)
  -- the saturated extension of `K₀`
  obtain ⟨K, S, ⟨j⟩, hK⟩ := exists_isMonster.{0, 0, u, u} (L := valLang) K₀
    (Order.succ (max ℵ₀ #K₀))
  have hmod : K₀ ⊨ Theory.acvf := model_acvf (O K₀) ValuedField.ne_top
  have hmodK : K ⊨ Theory.acvf := (j.theory_model_iff _).1 hmod
  obtain ⟨_, _, V, hV, rfl⟩ := exists_valStructure_eq_of_model_acvf K
  let _ : ValuedField K := ⟨V, hV⟩
  -- the image of `K₀` as a subfield
  obtain ⟨e, he, hVe⟩ := (O K₀).exists_ringHom_eq V j.toEmbedding
  let E : Subfield K := e.fieldRange
  have hEr : (E : Set K) = range j := by
    rw [RingHom.coe_fieldRange]
    exact congrArg range (funext he)
  have hEc : IsAlgClosed E := IsAlgClosed.of_ringEquiv _ _ e.rangeRestrictFieldEquiv
  have hEκ : #E < Order.succ (max ℵ₀ #K₀) := by
    refine lt_of_le_of_lt ?_ (Order.lt_succ _)
    exact (mk_le_of_surjective e.rangeRestrictFieldEquiv.surjective).trans (le_max_right _ _)
  have hEv : ∃ x ∈ E, 1 < v x := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ O K₀ := by
      by_contra! h
      exact ValuedField.ne_top (K := K₀) (eq_top_iff.2 fun x _ => h x)
    refine ⟨e x, e.mem_fieldRange_self x, not_le.1 fun h => hx ?_⟩
    rw [← hVe]
    exact ((O K).valuation_le_one_iff _).1 h
  -- the extension of `M₀`
  obtain ⟨M, _, jM, inc, hinc, hjM, hpt, hdef⟩ := exists_definable_extension_points j
    (L' := definableRel L' M₀) inc₀ hinc₀
      fun k S hS => hdef₀ k S (isDefinableSetOver_definableRel_iff.1 hS)
  rw [← hEr] at hdef
  have hsm := jM.elementarilyEquivalent.isStronglyMinimal_iff.1 (isStronglyMinimal_definableRel hM)
  have hacl : ∀ A : Set M, #A < Order.succ (max ℵ₀ #K₀) →
      (definableRel L' M₀).acl M A ≠ Set.univ := by
    intro A hA h
    -- otherwise the coordinates of all elements of `M` belong to a small subfield
    let E' : Subfield K := fclSubfield K (E ∪ ⋃ m ∈ A, range (inc m))
    have hE' : (E : Set K) ∪ ⋃ m ∈ A, range (inc m) ⊆ E' := (fcl K).le_closure _
    have hE'κ : #E' < Order.succ (max ℵ₀ #K₀) := by
      refine mk_fclSubfield_lt hκ₀ ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ₀.le hEκ ?_))
      refine (mk_biUnion_le _ _).trans_lt (mul_lt_of_lt hκ₀.le hA ?_)
      exact lt_of_le_of_lt (ciSup_le' fun m : A =>
        (finite_range (inc m.1)).mk_lt_aleph0.le) hκ₀
    have h₁ (m : M) (i : Fin n) : inc m i ∈ E' :=
      emb_mem_of_mem_acl hinc (hEv.imp fun x hx => ⟨hE' (.inl hx.1), hx.2⟩)
        (fun x hx => hE' (.inl hx)) hdef (A := A)
          (fun m hm i => hE' (.inr (mem_biUnion hm (mem_range_self i)))) (h ▸ mem_univ m) i
    -- but the universe of `M` is an infinite definable set
    have h₂ : valLang.IsDefinableSetOver (univ : Set K) (range inc) := by
      refine (congrArg (valLang.DefinableOver _) (funext fun x => propext ?_)).mp
        (DefinableOver.comp ((hdef 1 univ (.const_prop True)).mono (subset_univ _))
          (g := fun (x : Fin n → K) (p : Fin 1 × Fin n) => x p.2) (by fun_prop))
      constructor
      · rintro ⟨t, -, ht⟩
        exact ⟨t 0, funext fun l => (ht 0 l).symm⟩
      · rintro ⟨m, rfl⟩
        exact ⟨fun _ => m, mem_univ _, fun _ _ => rfl⟩
    have _ : Infinite M := hsm.1
    have h₃ := hK.isSaturated.le_mk_of_definable hκ₀.le (isDefinableSetOver_iff_definable.1 h₂)
      (infinite_range_of_injective hinc)
    refine (h₃.trans (mk_le_of_injective (β := Fin n → E') (f := fun x i => ⟨x.1 i, by
      obtain ⟨m, hm⟩ := x.2
      rw [← hm]
      exact h₁ m i⟩) fun x y hxy => Subtype.ext (funext fun i =>
        congrArg Subtype.val (congrFun hxy i)))).not_gt ?_
    rw [mk_pi, prod_const, mk_fin, lift_natCast, lift_uzero]
    exact power_nat_le_max.trans_lt (max_lt hE'κ hκ₀)
  refine ⟨K, _, inferInstance, _, _, M, _, j, jM, {
    isMonster := hK
    aleph0_lt := hκ₀
    sm := hsm
    emb := inc
    injective := hinc
    E := E
    mk_E_lt := hEκ
    isAlgClosed_E := hEc
    exists_one_lt := hEv
    definable := hdef
    infinite_acl := by
      -- every element of `M₀` is definable without parameters in the language of all relations
      have : Infinite M₀ := hM.1
      refine infinite_of_injective_forall_mem jM.injective fun m => ?_
      have h : L'.DefinableOver (univ : Set M₀) fun v : Fin 1 → M₀ => v 0 = m := by
        have hm : m ∈ L'.dcl M₀ (univ : Set M₀) := (L'.dcl M₀).le_closure _ (mem_univ m)
        fun_prop (disch := assumption)
      rw [← image_empty jM, jM.mem_acl_image_iff]
      exact dcl_subset_acl _ (mem_dcl_iff.2 (isDefinableSetOver_iff_definable.1
        (isDefinableSetOver_definableRel_iff.2 h)))
    acl_ne_univ := hacl
    excellent := exists_excellentFamily_of_elementary hM jM hlm fun A hA =>
      hacl A (hA.mk_lt_aleph0.trans hκ₀) }, fun x y => ?_, fun x y => ?_, hEr, hjM, hpt⟩
  · exact ((he _).symm.trans (map_add e x y)).trans (congrArg₂ _ (he x) (he y))
  · exact ((he _).symm.trans (map_mul e x y)).trans (congrArg₂ _ (he x) (he y))

/-- **The extension.** Let `K₀` be an algebraically closed field with a nontrivial valuation, and
let `M₀` be a strongly minimal structure that is not locally modular and whose universe is a
definable subset of a power of `K₀`, with relations that are definable in `K₀`. Then `M₀` has an
elementary extension, in the language of all its definable relations, that is a structure on a set
of points of a monster model as in `P0021.BigPair`. -/
theorem exists_bigPair {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [ValuedField K₀]
    {L' : Language.{u', v'}} {M₀ : Type w'} [L'.Structure M₀] (hM : L'.IsStronglyMinimal M₀)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M₀) (J : Trichotomy.InducedReduct valLang K₀ L' M₀)
    (hJ : InjOn J.proj J.carrier) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : ValuedField K) (κ : Cardinal.{u})
      (M : Type u) (_ : (definableRel L' M₀).Structure M),
      Nonempty (M₀ ↪ₑ[definableRel L' M₀] M) ∧
        Nonempty (BigPair K κ (definableRel L' M₀) M J.n) := by
  obtain ⟨inc₀, hinc₀, hdef₀⟩ := exists_inc_of_injOn J hJ
  obtain ⟨K, _, h, _, κ, M, _, -, jM, BP, -⟩ := exists_bigPair_over hM hlm hinc₀ hdef₀
  exact ⟨K, _, h, _, κ, M, _, ⟨jM⟩, ⟨BP⟩⟩

end P0021
