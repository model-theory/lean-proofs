module

public import Formalized.P0010.Setup.Basic
import Formalized.Common.DefinableChoice
import Formalized.Common.DefinableExtension
import Formalized.Common.DefinableRelations
import Formalized.Common.Monster
import Formalized.Common.OMinimalExtension
import Formalized.Common.OrderedFieldExtension

/-!
# The saturated extension and the big strongly minimal structure

Let `R` be an o-minimal structure on an ordered field in which the order, the addition and the
multiplication are definable, and let `M` be a strongly minimal structure that is a reduct of
a structure interpreted in `R`. This file constructs the extensions `K` of `R` and `M₁` of `M` that
are described by `P0010.Extension` (`P0010.exists_extension`).

* The language `L₁` has one relation symbol for every relation of `R` that is definable with
  parameters. Let `K` be a saturated elementary extension of `R` for this language. It is an ordered
  field, since the axioms of ordered fields are first-order (`exists_orderedField`), and it is
  o-minimal (`IsOMinimal.of_elementaryEmbedding`).
* By definable choice every element `x` of `M` is represented by one tuple `inc₀ x` in the set
  `I.carrier`, such that `inc₀` is definable. The representative of `x` is `pickTuple` of the set of
  all tuples that represent `x`.
* The language `L₂` has one relation symbol for every relation of `M` that is definable with
  parameters. The formulas that define the image of `inc₀`, and the images of the relations of `M`,
  define a structure `M₁` for `L₂` in `K`. It is an elementary extension of `M`
  (`exists_definable_extension`). Every element of `M` is definable without parameters in the
  language `L₂`, so infinitely many elements of `M₁` are algebraic over the empty set.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w w'

namespace P0010

/-- A strongly minimal structure is strongly minimal for the language of all definable relations. -/
private theorem isStronglyMinimal_definableRel {L' : Language.{u', v'}} {M : Type w'}
    [L'.Structure M] (hM : L'.IsStronglyMinimal M) :
    (definableRel L' M).IsStronglyMinimal M := by
  refine ⟨hM.1, fun n φ => ?_⟩
  -- a formula of the big language is a formula of `L'` with parameters
  have hφ : L'.IsDefinableSetOver (univ : Set M) {v : Fin n ⊕ Fin 1 → M | φ.Realize v} :=
    isDefinableSetOver_definableRel_iff.1
      (isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩))
  obtain ⟨s, c, F, -, hF, hFc⟩ := hφ.exists_family
  have h : L'.IsDefinableSetOver (∅ : Set M) {w : Fin (s + n) ⊕ Fin 1 → M |
      Sum.elim (fun i => w (.inl (Fin.natAdd s i))) (fun i => w (.inr i)) ∈
        F fun i => w (.inl (Fin.castAdd n i))} := by
    change L'.DefinableOver (∅ : Set M) fun w : Fin (s + n) ⊕ Fin 1 → M =>
      Sum.elim (fun i => w (.inl (Fin.natAdd s i))) (fun i => w (.inr i)) ∈
        F fun i => w (.inl (Fin.castAdd n i))
    fun_prop
  obtain ⟨ψ, hψ⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 h)
  obtain ⟨k, hk⟩ := hM.2 _ ψ
  refine ⟨k, fun u => ?_⟩
  have key (y : M) : ψ.Realize (Sum.elim (Fin.append c u) fun _ => y) ↔
      φ.Realize (Sum.elim u fun _ => y) := by
    refine (Set.ext_iff.1 hψ (Sum.elim (Fin.append c u) fun _ => y)).symm.trans ?_
    refine Iff.trans ?_ (Set.ext_iff.1 hFc (Sum.elim u fun _ => y))
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Fin.append_right, Fin.append_left]
  simpa only [key] using hk (Fin.append c u)

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] [L.IsOMinimal R] {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- Let `R` be an o-minimal structure on an ordered field in which the order, the addition and the
multiplication are definable, and let `M` be a strongly minimal structure that is a reduct of
a structure interpreted in `R`. Then `R` and `M` have elementary extensions as in `Extension`. -/
theorem exists_extension (hlt : (Set.univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (Set.univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (Set.univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) : Nonempty (Extension I) := by
  -- the language of all definable relations of `R` has a symbol for the order
  have hle : L.IsDefinableSetOver (univ : Set R) {z : Fin 2 → R | z 0 ≤ z 1} := by
    have h := (definableOver_iff_definable.2 hlt).comp (g := fun z : Fin 2 → R => ![z 1, z 0])
      (by fun_prop)
    exact (congrArg (L.DefinableOver univ) (funext fun z => propext not_lt)).mp h.not
  let : (definableRel L R).IsOrdered := ⟨⟨_, hle⟩⟩
  have : (definableRel L R).OrderedStructure R := ⟨fun x => Iff.rfl⟩
  have hdef {n : ℕ} (S : Set (Fin n → R)) :
      (∅ : Set R).Definable (definableRel L R) S ↔ (univ : Set R).Definable L S := by
    rw [← isDefinableSetOver_iff_definable, ← isDefinableSetOver_iff_definable]
    exact isDefinableSetOver_definableRel_iff
  have : DefinableField (definableRel L R) R := by
    constructor
    · exact definableOver_iff_definableFun.1 (.of_graph
        ((definableOver_iff_definable.2 ((hdef _).2 hadd)).comp
          (g := fun p : (Fin 2 → R) × R => ![p.1 0, p.1 1, p.2]) (by fun_prop)))
    · exact definableOver_iff_definableFun.1 (.of_graph
        ((definableOver_iff_definable.2 ((hdef _).2 hmul)).comp
          (g := fun p : (Fin 2 → R) × R => ![p.1 0, p.1 1, p.2]) (by fun_prop)))
  have : (definableRel L R).IsOMinimal R := ⟨fun S hS =>
    IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := L)
      ((definable_univ_iff hdef _).1 hS)⟩
  -- a saturated elementary extension of `R`
  obtain ⟨K, _, ⟨j⟩, hK⟩ := exists_isMonster.{0, w, w, w} (L := definableRel L R) R
    (Order.succ (max ℵ₀ (definableRel L R).card))
  obtain ⟨_, _, _, _, _, jadd, jmul⟩ := j.exists_orderedField
  have : (definableRel L R).IsOMinimal K := IsOMinimal.of_elementaryEmbedding j
  let : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  have big : IsBig (definableRel L R) K (Order.succ (max ℵ₀ (definableRel L R).card)) := by
    refine ⟨hK.isSaturated, ?_, ?_⟩
    · exact (le_max_left _ _).trans_lt (Order.lt_succ _)
    · rw [lift_id, lift_id]
      exact (le_max_right _ _).trans_lt (Order.lt_succ _)
  -- the relations of `M` as relations between tuples
  have hI (k : ℕ) (S : Set (Fin k → M)) (hS : L'.IsDefinableSetOver (univ : Set M) S) :
      (definableRel L R).DefinableOver (∅ : Set R) fun z : Fin k → Fin I.n → R =>
        (∀ i, z i ∈ I.carrier) ∧ (fun i => I.proj (z i)) ∈ S := by
    have h := isDefinableSetOver_definableRel_iff.2 (isDefinableSetOver_iff_definable.2
      (I.definable k S (isDefinableSetOver_iff_definable.1 hS)))
    exact DefinableOver.comp h (g := fun (z : Fin k → Fin I.n → R) p => z p.1 p.2) (by fun_prop)
  -- the tuples that represent the same element as `y`
  let E (y : Fin I.n → R) : Set (Fin I.n → R) :=
    {y' | y ∈ I.carrier ∧ y' ∈ I.carrier ∧ I.proj y = I.proj y'}
  have hE : (definableRel L R).DefinableOver (∅ : Set R) E := by
    have h := (hI 2 {v | v 0 = v 1} (by
      change L'.DefinableOver (univ : Set M) fun v : Fin 2 → M => v 0 = v 1
      fun_prop)).comp (g := fun p : (Fin I.n → R) × (Fin I.n → R) => ![p.1, p.2]) (by fun_prop)
    refine .ofPred ((congrArg _ (funext fun p => propext ?_)).mp h)
    rw [Fin.forall_fin_two]
    exact and_assoc
  -- choose a representative of every element of `M` in a definable way
  let inc₀ (x : M) : Fin I.n → R := pickTuple {y | y ∈ I.carrier ∧ I.proj y = x}
  have hinc₀ (y : Fin I.n → R) (hy : y ∈ I.carrier) : inc₀ (I.proj y) = pickTuple (E y) :=
    congrArg pickTuple (Set.ext fun y' =>
      ⟨fun h => ⟨hy, h.1, h.2.symm⟩, fun h => ⟨h.2.1, h.2.2.symm⟩⟩)
  have h₀ (x : M) : inc₀ x ∈ I.carrier ∧ I.proj (inc₀ x) = x := by
    obtain ⟨y, hy, rfl⟩ := I.surjOn (mem_univ x)
    have h := pickTuple_mem ((hE.mono (empty_subset univ)).isDefinableSetOver
      (.const_tuple fun i => ((definableRel L R).dcl R).le_closure _ (mem_univ (y i))))
      ⟨y, hy, hy, rfl⟩
    rw [hinc₀ y hy]
    exact ⟨h.2.1, h.2.2.symm⟩
  have hinj : Function.Injective inc₀ := fun x x' h => by rw [← (h₀ x).2, h, (h₀ x').2]
  have hdef₀ (k : ℕ) (S : Set (Fin k → M)) (hS : L'.IsDefinableSetOver (univ : Set M) S) :
      (definableRel L R).IsDefinableSetOver (∅ : Set R) {z : Fin k × Fin I.n → R |
        ∃ x ∈ S, ∀ i l, z (i, l) = inc₀ (x i) l} := by
    have h₁ : (definableRel L R).DefinableOver (∅ : Set R) fun z : Fin k → Fin I.n → R =>
        ∀ i, pickTuple (E (z i)) = z i := by fun_prop
    refine (congrArg _ (funext fun z => propext ?_)).mp (((hI k S hS).and h₁).comp
      (g := fun (z : Fin k × Fin I.n → R) i l => z (i, l)) (by fun_prop))
    constructor
    · rintro ⟨⟨h, h'⟩, h''⟩
      exact ⟨_, h', fun i l => (congrFun ((hinc₀ _ (h i)).trans (h'' i)) l).symm⟩
    · rintro ⟨x, hx, hz⟩
      obtain rfl : z = fun p => inc₀ (x p.1) p.2 := funext fun p => hz p.1 p.2
      refine ⟨⟨fun i => (h₀ (x i)).1, ?_⟩, fun i => ?_⟩
      · exact (congrArg (· ∈ S) (funext fun i => (h₀ (x i)).2)).mpr hx
      · exact (hinc₀ _ (h₀ (x i)).1).symm.trans (congrArg inc₀ (h₀ (x i)).2)
  -- the extension of `M`
  obtain ⟨M₁, _, jM, inc, h₁, h₂, h₃, h₄⟩ := j.exists_definable_extension
    (L' := definableRel L' M) inc₀ hinj
    fun k S hS => hdef₀ k S (isDefinableSetOver_definableRel_iff.1 hS)
  have hsm := isStronglyMinimal_definableRel hM
  exact ⟨{
    L₁ := definableRel L R
    definable_iff := hdef
    K := K
    j := j
    j_add := jadd
    j_mul := jmul
    κ := _
    big := big
    L₂ := definableRel L' M
    definable_iff' := fun S => by
      rw [← isDefinableSetOver_iff_definable, ← isDefinableSetOver_iff_definable]
      exact isDefinableSetOver_definableRel_iff
    M₁ := M₁
    jM := jM
    sm := jM.elementarilyEquivalent.isStronglyMinimal_iff.1 hsm
    infinite_acl := by
      -- every element of `M` is definable without parameters in the language of all relations
      have : Infinite M := hM.1
      refine infinite_of_injective_forall_mem jM.injective fun m => ?_
      have h : L'.DefinableOver (univ : Set M) fun v : Fin 1 → M => v 0 = m := by
        have hm : m ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ m)
        fun_prop (disch := assumption)
      rw [← image_empty jM, jM.mem_acl_image_iff]
      exact dcl_subset_acl _ (mem_dcl_iff.2 (isDefinableSetOver_iff_definable.1
        (isDefinableSetOver_definableRel_iff.2 h)))
    inc₀ := inc₀
    inc₀_mem := fun x => (h₀ x).1
    proj_inc₀ := fun x => (h₀ x).2
    definable_inc₀ := by
      have h : (definableRel L R).DefinableOver (∅ : Set R) fun y : Fin I.n → R =>
          y ∈ I.carrier := by
        refine (congrArg _ (funext fun y => propext ?_)).mp
          ((hI 1 univ (.const_prop True)).comp (g := fun (y : Fin I.n → R) _ => y) (by fun_prop))
        exact ⟨fun h => h.1 0, fun h => ⟨fun _ => h, mem_univ _⟩⟩
      have h' : (definableRel L R).DefinableOver (∅ : Set R)
          fun p : (Fin I.n → R) × (Fin I.n → R) => pickTuple (E p.1) = p.2 := by fun_prop
      refine isDefinableSetOver_iff_definable.1 (isDefinableSetOver_definableRel_iff.1
        ((congrArg _ (funext fun z => propext ?_)).mp (((h.comp .fst).and h').comp
          (g := fun z : Fin I.n ⊕ Fin I.n → R => (z ∘ Sum.inl, z ∘ Sum.inr)) (by fun_prop))))
      exact and_congr_right fun hz => by rw [hinc₀ _ hz]
    inc := inc
    injective_inc := h₁
    inc_jM := h₂
    mem_of_mem := h₃
    definable_inc := h₄ }⟩

end P0010
