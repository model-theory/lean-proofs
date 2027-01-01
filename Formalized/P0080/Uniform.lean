module

public import Formalized.Common.FinitelyManyFormulas
public import Formalized.P0080.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# d-minimal structures are tame

If a set is the union of `k` discrete sets, then it becomes empty when we remove its isolated points
`k` times (`P0080.iterate_relDerivedSet_iUnion`). So for every definable subset with empty interior
of a d-minimal structure `M` there is a number `k` with this property. By the compactness theorem,
the same number `k` works for all members with empty interior of a definable family of subsets of
`M` that is indexed by the elements of `M` (`P0080.IsDMinimal.tame`). For this one needs a formula
that describes the points of a definable set that are not isolated in it.
-/

@[expose] public section

open Set Topology

namespace P0080

/-! ### Finite unions of discrete sets -/

section Discrete

variable {X : Type*} [TopologicalSpace X]

theorem iterate_relDerivedSet_subset (S : Set X) (j : ℕ) : relDerivedSet^[j] S ⊆ S := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact relDerivedSet_subset.trans ih

theorem iterate_relDerivedSet_eq_empty_of_le {S : Set X} {j k : ℕ} (hjk : j ≤ k)
    (h : relDerivedSet^[j] S = ∅) : relDerivedSet^[k] S = ∅ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hjk
  rw [Function.iterate_add_apply, h]
  exact subset_empty_iff.1 (iterate_relDerivedSet_subset _ _)

variable [T1Space X]

/-- Let `S` be the union of the discrete sets `D i`. If a point of `S` is still there after we have
removed the isolated points `j` times, then every neighbourhood of this point meets more than `j` of
the sets `D i`. -/
theorem exists_finset_of_mem_iterate {ι : Type*} {D : ι → Set X} (hD : ∀ i, IsDiscrete (D i))
    (j : ℕ) : ∀ x ∈ relDerivedSet^[j] (⋃ i, D i), ∀ W, IsOpen W → x ∈ W →
      ∃ s : Finset ι, j < s.card ∧ ∀ i ∈ s, (W ∩ D i).Nonempty := by
  classical
  induction j with
  | zero =>
    intro x hx W _ hxW
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨{i}, by simp, by simpa using ⟨x, hxW, hi⟩⟩
  | succ j ih =>
    intro x hx W hW hxW
    obtain ⟨i, hi⟩ := mem_iUnion.1 (iterate_relDerivedSet_subset _ _ hx)
    obtain ⟨U, hU, hUi⟩ := isOpen_inter_eq_singleton_of_mem_discrete (hD i) hi
    have hxU : x ∈ U := (hUi.symm.subset rfl).1
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨y, ⟨⟨hyW, hyU⟩, hy⟩, hyx⟩ :=
      accPt_iff_nhds.1 hx.1 _ ((hW.inter hU).mem_nhds ⟨hxW, hxU⟩)
    obtain ⟨s, hs, hsW⟩ := ih y hy (W ∩ U ∩ {x}ᶜ) ((hW.inter hU).inter isOpen_compl_singleton)
      ⟨⟨hyW, hyU⟩, hyx⟩
    have his : i ∉ s := fun his => by
      obtain ⟨z, ⟨⟨-, hzU⟩, hzx⟩, hz⟩ := hsW i his
      exact hzx (hUi.subset ⟨hzU, hz⟩)
    refine ⟨insert i s, by rw [Finset.card_insert_of_notMem his]; omega, fun l hl => ?_⟩
    obtain rfl | hl := Finset.mem_insert.1 hl
    · exact ⟨x, hxW, hi⟩
    · exact (hsW l hl).mono (inter_subset_inter_left _ (inter_subset_left.trans inter_subset_left))

/-- A union of `k` discrete sets becomes empty when we remove its isolated points `k` times. This is
well known; see Andújar Guerrero (*NTP₂ topological structures*, arXiv:2604.24522v1, Remark 9.1),
and see Friedman and Miller (*Expansions of o-minimal structures by fast sequences*, J. Symb. Log.
70 (2005), 410–418, 1.2) for closed subsets of the real line. -/
theorem iterate_relDerivedSet_iUnion {k : ℕ} {D : Fin k → Set X} (hD : ∀ i, IsDiscrete (D i)) :
    relDerivedSet^[k] (⋃ i, D i) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, hs, -⟩ := exists_finset_of_mem_iterate hD k x hx univ isOpen_univ trivial
  exact absurd (s.card_le_univ.trans_eq (Fintype.card_fin k)) hs.not_ge

end Discrete

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Formulas for topological notions -/

section Formulas

variable {L : Language.{u, v}} [L.IsOrdered] {γ : Type*}

/-- The formula `x < y`, where `x` and `y` are variables. -/
def ltFormula (x y : γ) : L.Formula γ := Term.lt (n := 0) (.var (.inl x)) (.var (.inl y))

/-- Let `φ(v, x)` be a formula. This is a formula that defines, for every `v`, the set of all points
of the set `φ(v, M)` that are not isolated in it. -/
noncomputable def derivedFormula (φ : L.Formula (γ ⊕ Unit)) : L.Formula (γ ⊕ Unit) :=
  φ ⊓ Formula.iAlls (Fin 2)
    ((ltFormula (.inr 0) (.inl (.inr ()))).imp ((ltFormula (.inl (.inr ())) (.inr 1)).imp
      (Formula.iExs Unit (φ.relabel (Sum.map (Sum.inl ∘ Sum.inl) id) ⊓
        (Formula.not (Term.equal (.var (.inr ())) (.var (.inl (.inl (.inr ()))))) ⊓
          (ltFormula (.inl (.inr 0)) (.inr ()) ⊓ ltFormula (.inr ()) (.inl (.inr 1))))))))

/-- Let `φ(v, x)` be a formula. This formula says that the set `φ(v, M)` has empty interior. -/
noncomputable def emptyInteriorFormula (φ : L.Formula (γ ⊕ Unit)) : L.Formula γ :=
  Formula.iAlls (Fin 2) ((ltFormula (.inr 0) (.inr 1)).imp (Formula.iExs Unit
    ((ltFormula (.inl (.inr 0)) (.inr ()) ⊓ ltFormula (.inr ()) (.inl (.inr 1))) ⊓
      (φ.relabel (Sum.map Sum.inl id)).not)))

variable {N : Type*} [LinearOrder N] [L.Structure N] [L.OrderedStructure N] {v : γ → N}

@[simp]
theorem realize_ltFormula {x y : γ} : (ltFormula x y : L.Formula γ).Realize v ↔ v x < v y := by
  simp [ltFormula, Formula.Realize]

variable [TopologicalSpace N] [OrderTopology N] [NoMinOrder N] [NoMaxOrder N]

theorem setOf_realize_derivedFormula (φ : L.Formula (γ ⊕ Unit)) :
    {x | (derivedFormula φ).Realize (Sum.elim v fun _ => x)} =
      relDerivedSet {x | φ.Realize (Sum.elim v fun _ => x)} := by
  have key (x : N) (a : Fin 2 → N) (y : Unit → N) :
      Sum.elim (Sum.elim (Sum.elim v fun _ : Unit => x) a) y ∘
        Sum.map (Sum.inl ∘ Sum.inl) id = Sum.elim v fun _ => y () := by
    ext (_ | _) <;> rfl
  ext x
  rw [mem_relDerivedSet_iff]
  simp only [derivedFormula, mem_ofPred_eq, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, realize_ltFormula, Formula.realize_iExs, Formula.realize_relabel,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, key]
  refine and_congr_right fun _ => ⟨fun h a b ha hb => ?_, fun h a ha hb => ?_⟩
  · obtain ⟨y, hy⟩ := h ![a, b] ha hb
    exact ⟨y (), hy⟩
  · obtain ⟨y, hy⟩ := h (a 0) (a 1) ha hb
    exact ⟨fun _ => y, hy⟩

theorem realize_emptyInteriorFormula [DenselyOrdered N] (φ : L.Formula (γ ⊕ Unit)) :
    (emptyInteriorFormula φ).Realize v ↔
      interior {x | φ.Realize (Sum.elim v fun _ => x)} = ∅ := by
  have key (a : Fin 2 → N) (y : Unit → N) :
      Sum.elim (Sum.elim v a) y ∘ Sum.map Sum.inl id = Sum.elim v fun _ => y () := by
    ext (_ | _) <;> rfl
  rw [← not_nonempty_iff_eq_empty, interior_nonempty_iff]
  simp only [emptyInteriorFormula, mem_ofPred_eq, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, realize_ltFormula, Formula.realize_iExs, Formula.realize_relabel,
    Formula.realize_not, Sum.elim_inl, Sum.elim_inr, key]
  push Not
  refine ⟨fun h a b hab => ?_, fun h a ha => ?_⟩
  · obtain ⟨y, hy⟩ := h ![a, b] hab
    exact ⟨y (), and_assoc.1 hy⟩
  · obtain ⟨y, hy⟩ := h (a 0) (a 1) ha
    exact ⟨fun _ => y, and_assoc.2 hy⟩

theorem setOf_realize_iterate_derivedFormula (φ : L.Formula (γ ⊕ Unit)) (k : ℕ) :
    {x | (derivedFormula^[k] φ).Realize (Sum.elim v fun _ => x)} =
      relDerivedSet^[k] {x | φ.Realize (Sum.elim v fun _ => x)} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', setOf_realize_derivedFormula,
      ih]

/-- Let `φ(v, x)` be a formula. This formula says that, if the set `φ(v, M)` has empty interior,
then it becomes empty when we remove its isolated points `k` times. -/
noncomputable def boundFormula (φ : L.Formula (γ ⊕ Unit)) (k : ℕ) : L.Formula γ :=
  (emptyInteriorFormula φ).imp (Formula.iExs Unit (derivedFormula^[k] φ)).not

theorem realize_boundFormula [DenselyOrdered N] (φ : L.Formula (γ ⊕ Unit)) (k : ℕ) :
    (boundFormula φ k).Realize v ↔ (interior {x | φ.Realize (Sum.elim v fun _ => x)} = ∅ →
      relDerivedSet^[k] {x | φ.Realize (Sum.elim v fun _ => x)} = ∅) := by
  rw [boundFormula, Formula.realize_imp, realize_emptyInteriorFormula, Formula.realize_not,
    Formula.realize_iExs, ← setOf_realize_iterate_derivedFormula, not_exists]
  refine imp_congr_right fun _ => ?_
  rw [eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx => h (fun _ => x) hx, fun h x hx => h (x ()) hx⟩

end Formulas

/-! ### Compactness -/

/-- Every definable subset with empty interior of a structure that is elementarily equivalent to a
d-minimal structure becomes empty when we remove its isolated points finitely many times. -/
theorem IsDMinimal.exists_iterate_eq_empty {L : Language.{u, v}} [L.IsOrdered] {M : Type w}
    [LinearOrder M] [L.Structure M] (h : IsDMinimal L M) (N : Type (max u v w)) [LinearOrder N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] [L.OrderedStructure N] (hN : M ≅[L] N)
    {S : Set N} (hS : (univ : Set N).Definable₁ L S) (hS' : interior S = ∅) :
    ∃ k, relDerivedSet^[k] S = ∅ := by
  obtain ⟨U, k, D, hU, hD, rfl⟩ := h.exists_eq_union N hN S hS
  have : U = ∅ := subset_empty_iff.1 (hS' ▸ interior_maximal subset_union_left hU)
  rw [this, empty_union]
  exact ⟨k, iterate_relDerivedSet_iUnion hD⟩

/-- An instance `φ(v, N)` of a formula `φ(v, x)` is definable. -/
theorem definable₁_setOf_realize {L : Language} {N : Type*} [L.Structure N] {γ : Type*}
    (φ : L.Formula (γ ⊕ Unit)) (v : γ → N) :
    (univ : Set N).Definable₁ L {x | φ.Realize (Sum.elim v fun _ => x)} := by
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim (fun c => .inl ⟨v c, trivial⟩) fun _ => .inr 0), ?_⟩
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  ext (_ | _) <;> rfl

variable {L : Language.{u, v}} [L.IsOrdered] {M : Type w} [LinearOrder M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M]

/-- **d-minimal structures are tame.** -/
theorem IsDMinimal.tame (h : IsDMinimal L M) : Tame L M where
  exists_isLUB hS hne hb :=
    (h.definablyComplete _ (isDefinableSet_iff_definable₁.1 hS) hne).1 hb
  exists_isGLB hS hne hb :=
    (h.definablyComplete _ (isDefinableSet_iff_definable₁.1 hS) hne).2 hb
  exists_iterate_eq_empty {E} hE := by
    classical
    obtain hM | hM := isEmpty_or_nonempty M
    · exact ⟨0, fun t => (hM.false t).elim⟩
    -- The family is defined by a formula `φ(c, t, x)`, where `c` stands for all elements of `M`.
    have hE' : L.DefinableMap M fun v : Unit ⊕ Unit → M => v (.inr ()) ∈ E (v (.inl ())) := by
      fun_prop
    obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 (definableMap_iff_definable.1 hE')
    let ψ : L.Formula (((univ : Set M) ⊕ Unit) ⊕ Unit) :=
      φ.relabel (Equiv.sumAssoc _ _ _).symm
    let c (t : M) : (univ : Set M) ⊕ Unit → M := Sum.elim (fun c => (c : M)) fun _ => t
    have hψ (t : M) : {x | ψ.Realize (Sum.elim (c t) fun _ => x)} = E t := by
      ext x
      have := Set.ext_iff.1 hφ (Sum.elim (fun _ => t) fun _ => x)
      simp only [mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl] at this
      rw [this, mem_ofPred_eq, Formula.realize_relabel]
      refine iff_of_eq (congrArg _ ?_)
      ext (_ | _ | _) <;> rfl
    have hT : M ⊨ L.completeTheory M := Theory.model_iff_subset_completeTheory.2 Subset.rfl
    obtain ⟨s, hs⟩ := Theory.exists_finset_forall_exists_realize (T := L.completeTheory M)
      (boundFormula ψ) fun N v => by
        have hN : M ≅[L] N := elementarilyEquivalent_iff.2 fun σ => by
          obtain hσ | hσ := completeTheory.mem_or_not_mem L M σ
          · exact iff_of_true hσ ((L.completeTheory M).realize_sentence_of_mem hσ)
          · exact iff_of_false ((Sentence.realize_not M).1 hσ)
              ((Sentence.realize_not N).1 ((L.completeTheory M).realize_sentence_of_mem hσ))
        have : N ⊨ L.dlo := hN.theory_model
        let := L.linearOrderOfModels N
        have : L.OrderedStructure N := inferInstance
        let := Preorder.topology N
        have : OrderTopology N := ⟨rfl⟩
        have := L.denselyOrdered_of_dlo N
        have := L.noTopOrder_of_dlo N
        have := L.noBotOrder_of_dlo N
        have := NoTopOrder.to_noMaxOrder N
        have := NoBotOrder.to_noMinOrder N
        by_cases hS : interior {x | ψ.Realize (Sum.elim v fun _ => x)} = ∅
        · obtain ⟨k, hk⟩ := h.exists_iterate_eq_empty N hN (definable₁_setOf_realize ψ v) hS
          exact ⟨k, (realize_boundFormula ψ k).2 fun _ => hk⟩
        · exact ⟨0, (realize_boundFormula ψ 0).2 fun hS' => absurd hS' hS⟩
    refine ⟨s.sup id, fun t ht => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hs (Theory.ModelType.of _ M) (c t)
    have := (realize_boundFormula (N := M) (v := c t) ψ k).1 hk'
    rw [hψ] at this
    exact iterate_relDerivedSet_eq_empty_of_le (Finset.le_sup (f := id) hk) (this ht)

end P0080
