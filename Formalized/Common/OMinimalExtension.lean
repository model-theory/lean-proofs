module

public import Formalized.Common.DefinableOver
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Formalized.Common.DefinableChoice
import Formalized.Common.ElementaryDefinable
import Formalized.Common.ElementaryTransfer
import Formalized.Common.OMinimalUniformFiniteness
import Mathlib.Algebra.Order.Field.Subfield
import PaperLib.ModelTheory.OMinimality.Basic

/-!
# Elementary extensions of o-minimal expansions of ordered fields are o-minimal

Let `K` be an ordered field with additional structure in which addition and multiplication are
definable without parameters. We prove that `K` is o-minimal if it is an elementary extension of an
o-minimal structure (`IsOMinimal.of_elementaryEmbedding`).

The elementary substructures of `K` are again expansions of ordered fields. Let `S` be one of them
that is o-minimal, and let `t` be an element of `K`. A set that is definable with parameters from
`S` and the parameter `t` is a member `E t` of a family that is definable over `S`. The two steps of
the proof are the following.

* Definable choice in `S` gives a function whose graph is defined by a formula with parameters from
  `S`. The same formula defines a choice function for the family `E` in `K`. Hence every nonempty
  set `E t` has an element that is definable over `S ∪ {t}`, and the set of all elements that are
  definable over `S ∪ {t}` is an elementary substructure of `K`.
* By uniform finiteness the sets `E s`, `s ∈ S`, are unions of at most `k` points and `k` open
  intervals, for some `k`. This is a first-order condition on `s`, so that it also holds for `E t`.
  Hence the new elementary substructure is o-minimal.

If we repeat this, we see that every finite subset of `K` is contained in an o-minimal elementary
substructure of `K`. Every definable subset of `K` has only finitely many parameters, and it follows
that it is a finite union of points and open intervals.

The theorem is true for all o-minimal structures: J. F. Knight, A. Pillay and C. Steinhorn,
*Definable sets in ordered structures II*, Trans. Amer. Math. Soc. 295 (1986), 593–605.
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-! ### Transfer of the interval complexity -/

/-- For a definable family of subsets of the line, the condition that a member is a union of at most
`k` points and at most `k` open intervals is definable. -/
private theorem definableOver_hasIntervalComplexityLe [L.IsOrdered] {M : Type w} [LinearOrder M]
    [Nonempty M] [L.Structure M] [L.OrderedStructure M] {A : Set M} {E : M → Set M}
    (hE : L.DefinableOver A E) (k : ℕ) :
    L.DefinableOver A fun x => (E x).HasIntervalComplexityLe k := by
  have h : L.DefinableOver A fun w : Fin 1 ⊕ Fin 1 → M => w (.inr 0) ∈ E (w (.inl 0)) := by
    fun_prop
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 (definableOver_iff_definable.1 h)
  refine definableOver_iff_definable₁.2 (definable_iff_exists_formula_sum.2
    ⟨intervalComplexityLeFormula
      (φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))) k, ?_⟩)
  ext v
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq,
    realize_intervalComplexityLeFormula_iff]
  refine iff_of_eq (congrArg (fun S : Set M => S.HasIntervalComplexityLe k) ?_)
  ext y
  refine ((Set.ext_iff.1 hφ) (Sum.elim v ![y])).trans ?_
  rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  ext (a | a | a) <;> rfl

/-- Let `j : N → M` be an elementary embedding. A subset of `M` that is definable over the image of
`N` is a union of at most `k` points and at most `k` open intervals if and only if this is true for
its set of points in `N`. -/
private theorem hasIntervalComplexityLe_preimage_iff [L.IsOrdered] {M : Type w} [LinearOrder M]
    [L.Structure M] [L.OrderedStructure M] {N : Type w'} [LinearOrder N] [Nonempty N]
    [L.Structure N] [L.OrderedStructure N] (j : N ↪ₑ[L] M) {D : Set M}
    (hD : L.IsDefinableSetOver (Set.range j) D) (k : ℕ) :
    (j ⁻¹' D).HasIntervalComplexityLe k ↔ D.HasIntervalComplexityLe k := by
  have : Nonempty M := ⟨j (Classical.arbitrary N)⟩
  have hD' : L.IsDefinableSetOver (j '' Set.univ) {x : Fin 1 → M | x 0 ∈ D} := by
    rw [image_univ]
    exact DefinableOver.comp (f := fun x => x ∈ D) hD (.apply 0)
  obtain ⟨φ, c, hc, h, h'⟩ := j.exists_formula_of_isDefinableSetOver hD'
  have h₁ : D = {y | φ.Realize (Sum.elim (fun a => (a : M)) ![y])} := by
    ext y
    exact Set.ext_iff.1 h ![y]
  have h₂ : j ⁻¹' D = {y | φ.Realize (Sum.elim (fun a => (c a : N)) ![y])} := by
    ext y
    exact h' ![y]
  rw [h₂]
  conv_rhs => rw [h₁]
  rw [← realize_intervalComplexityLeFormula_iff,
    ← realize_intervalComplexityLeFormula_iff, ← j.map_formula]
  exact iff_of_eq (congrArg _ (funext hc))

/-! ### Elementary substructures of expansions of ordered fields -/

private instance [L.IsOrdered] {M : Type w} [LE M] [L.Structure M] [L.OrderedStructure M]
    (S : L.ElementarySubstructure M) : L.OrderedStructure S :=
  ⟨fun x => relMap_leSymb (S.subtype ∘ x)⟩

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered]
  [L.Structure K] [L.OrderedStructure K] [DefinableField L K]

omit [L.IsOrdered] [L.OrderedStructure K] in
/-- An elementary substructure of an expansion of an ordered field is a subfield, and it is itself
an expansion of an ordered field. -/
private theorem exists_field (S : L.ElementarySubstructure K) :
    ∃ _ : Field S, IsStrictOrderedRing S ∧ DefinableField L S := by
  have mem {a : K} (h : L.DefinableOver (S : Set K) fun _ : K => a) : a ∈ S := by
    have := DefinableOver.mem_dcl h
    rwa [S.dcl_eq] at this
  have dcl {a : K} (h : a ∈ S) : a ∈ L.dcl K (S : Set K) := (L.dcl K).le_closure _ h
  let F : Subfield K :=
    { carrier := S
      mul_mem' := fun ha hb => mem (.mul (.const (dcl ha)) (.const (dcl hb)))
      one_mem' := mem .one
      add_mem' := fun ha hb => mem (.add (.const (dcl ha)) (.const (dcl hb)))
      zero_mem' := mem .zero
      neg_mem' := fun ha => mem (.neg (.const (dcl ha)))
      inv_mem' := fun _ ha => mem (.inv (.const (dcl ha))) }
  let : Field S := inferInstanceAs (Field F)
  refine ⟨inferInstance, inferInstanceAs (IsStrictOrderedRing F), ⟨?_, ?_⟩⟩
  · refine definableOver_iff_definableFun.1 (.of_graph ?_)
    have h := S.subtype.isDefinableSetOver_comp (A := ∅) (α := Fin 3)
      (S := {v | v 0 + v 1 = v 2}) (by
        rw [image_empty]
        change L.DefinableOver (∅ : Set K) fun v : Fin 3 → K => v 0 + v 1 = v 2
        fun_prop)
    have h' := DefinableOver.comp h (g := fun p : (Fin 2 → S) × S => ![p.1 0, p.1 1, p.2])
      (by fun_prop)
    refine (congrArg (L.DefinableOver (∅ : Set S)) (funext fun p => propext ?_)).mp h'
    exact (Subtype.ext_iff (a1 := p.1 0 + p.1 1) (a2 := p.2)).symm
  · refine definableOver_iff_definableFun.1 (.of_graph ?_)
    have h := S.subtype.isDefinableSetOver_comp (A := ∅) (α := Fin 3)
      (S := {v | v 0 * v 1 = v 2}) (by
        rw [image_empty]
        change L.DefinableOver (∅ : Set K) fun v : Fin 3 → K => v 0 * v 1 = v 2
        fun_prop)
    have h' := DefinableOver.comp h (g := fun p : (Fin 2 → S) × S => ![p.1 0, p.1 1, p.2])
      (by fun_prop)
    refine (congrArg (L.DefinableOver (∅ : Set S)) (funext fun p => propext ?_)).mp h'
    exact (Subtype.ext_iff (a1 := p.1 0 * p.1 1) (a2 := p.2)).symm

omit [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K] [DefinableField L K]
  [LinearOrder K] [Field K] in
/-- A set that is defined with the parameter `t` and with parameters from `A` is a member of a
family of sets with one parameter that is definable over `A`. -/
private theorem exists_family_insert {A : Set K} {t : K} {D : Set K}
    (hD : L.IsDefinableSetOver (insert t A) D) :
    ∃ E : K → Set K, L.DefinableOver A E ∧ E t = D := by
  classical
  have hD' : L.IsDefinableSetOver (insert t A) {x : Fin 1 → K | x 0 ∈ D} :=
    DefinableOver.comp (f := fun x => x ∈ D) hD (.apply 0)
  obtain ⟨s, c, F, hc, hF, h⟩ := hD'.exists_family
  have hF' := hF.mono (empty_subset A)
  have hc' : L.DefinableOver A fun x : K => fun i => if c i = t then x else c i := by
    refine .pi fun i => ?_
    by_cases hi : c i = t
    · simpa only [hi, ite_true] using DefinableOver.id
    · simpa only [hi, ite_false] using
        DefinableOver.const ((L.dcl K).le_closure _ ((hc i).resolve_left hi))
  refine ⟨fun x => {y | ![y] ∈ F fun i => if c i = t then x else c i},
    .ofPred (.mem ((hF'.comp hc').comp .fst) (by fun_prop)), ?_⟩
  have : (fun i => if c i = t then t else c i) = c := by
    ext i
    split_ifs with hi
    · exact hi.symm
    · rfl
  ext y
  rw [mem_ofPred_eq, this, h]
  rfl

/-- Let `S` be an o-minimal elementary substructure of `K`, and let `t` be an element of `K`. The
elements that are definable over `S ∪ {t}` form an o-minimal elementary substructure. -/
private theorem exists_isOMinimal_insert (S : L.ElementarySubstructure K) (hS : L.IsOMinimal S)
    (t : K) : ∃ S' : L.ElementarySubstructure K, (S : Set K) ⊆ S' ∧ t ∈ S' ∧ L.IsOMinimal S' := by
  obtain ⟨_, _, _⟩ := exists_field S
  have hrange (S : L.ElementarySubstructure K) : Set.range S.subtype = (S : Set K) :=
    Subtype.range_coe
  -- the family of the sets of points in `S` of the members of a definable family
  have trace {E : K → Set K} (hE : L.DefinableOver (S : Set K) E) :
      L.DefinableOver (univ : Set S) fun s : S => {y : S | (y : K) ∈ E s} := by
    have h := S.subtype.isDefinableSetOver_comp (A := univ) (α := Fin 2)
      (S := {v | v 1 ∈ E (v 0)}) (by
        rw [image_univ, hrange]
        change L.DefinableOver (S : Set K) fun v : Fin 2 → K => v 1 ∈ E (v 0)
        fun_prop)
    exact DefinableOver.set_iff.2
      (DefinableOver.comp h (g := fun p : S × S => ![p.1, p.2]) (by fun_prop))
  -- the elements that are definable over `S ∪ {t}` form an elementary substructure
  have hmeets : L.MeetsDefinable (L.dcl K (insert t (S : Set K))) := by
    intro D hne hD
    obtain ⟨E, hE, rfl⟩ := exists_family_insert
      (isDefinableSetOver_iff_definable₁.2 (Definable.of_subset_dcl hD subset_rfl))
    -- there is a definable choice function `g` for the traces on `S`; it is given by a set `T`
    obtain ⟨g, hg, hg'⟩ := exists_definableOver_forall (P := fun s y : S => (y : K) ∈ E s)
      (DefinableOver.set_iff.1 (trace hE))
    obtain ⟨T, hT, hT'⟩ := S.subtype.exists_isDefinableSetOver_comp (A := univ)
      (S := {v : Fin 2 → S | g (v 0) = v 1}) (by
        change L.DefinableOver (univ : Set S) fun v : Fin 2 → S => g (v 0) = v 1
        fun_prop)
    rw [image_univ, hrange] at hT
    -- the set `T` is the graph of a choice function for the family `E`
    have key := S.subtype.forall_of_forall (P := fun x => (∃ y, y ∈ E x) →
      ∃ y, y ∈ E x ∧ ![x, y] ∈ T ∧ ∀ y', ![x, y'] ∈ T → y' = y)
      (by rw [hrange]; fun_prop (disch := assumption)) (fun s hs => ?_) t hne
    · obtain ⟨y, hy, hy', hy''⟩ := key
      refine ⟨y, hy, mem_dcl_iff.2 (definableOver_iff_definable₁.1 ?_)⟩
      have ht : t ∈ L.dcl K (insert t (S : Set K)) := (L.dcl K).le_closure _ (mem_insert _ _)
      have hT := hT.mono (subset_insert t _)
      have h : L.DefinableOver (insert t (S : Set K)) fun x => ![t, x] ∈ T := by
        fun_prop (disch := assumption)
      refine (congrArg (L.DefinableOver _) (funext fun x => propext ?_)).mp h
      exact ⟨hy'' x, fun h => by rwa [show x = y from h]⟩
    · have hs₀ : (s : K) ∈ L.dcl K (S : Set K) := (L.dcl K).le_closure _ s.2
      have hs' : L.IsDefinableSetOver (S : Set K) (E s) := hE.isDefinableSetOver (.const hs₀)
      obtain ⟨a, ha⟩ := S.subtype.exists_mem (by rwa [hrange]) hs
      have hvec (a : S) : S.subtype ∘ ![s, a] = ![(s : K), (a : K)] := by
        ext i; fin_cases i <;> rfl
      refine ⟨g s, hg' s ⟨a, ha⟩, ?_, fun y' hy' => ?_⟩
      · exact hvec (g s) ▸ (hT' ![s, g s]).2 rfl
      · have hgs : (g s : K) ∈ L.dcl K (S : Set K) := (L.dcl K).le_closure _ (g s).2
        refine S.subtype.forall_of_forall (P := fun y' => ![(s : K), y'] ∈ T → y' = g s)
          (by rw [hrange]; fun_prop (disch := assumption)) (fun a ha => ?_) y' hy'
        have : g s = a := (hT' ![s, a]).1 ((hvec a).symm ▸ ha)
        rw [this]
        rfl
  let S' := hmeets.toElementarySubstructure
  have hS' : (S' : Set K) = L.dcl K (insert t (S : Set K)) := hmeets.closure_eq_self
  have hsub : insert t (S : Set K) ⊆ S' := by
    rw [hS']
    exact (L.dcl K).le_closure _
  refine ⟨S', (subset_insert _ _).trans hsub, hsub (mem_insert _ _), isOMinimal_iff.2 ?_⟩
  -- a definable subset of this substructure is the set of points of a member `E t` of a definable
  -- family; for the parameters from `S` the interval complexity of the members is bounded
  intro D hD
  obtain ⟨T, hT, hT'⟩ := S'.subtype.exists_isDefinableSetOver_comp
    (isDefinableSetOver_iff_definable.2 hD)
  rw [image_univ, hrange] at hT
  have hT₁ : L.IsDefinableSetOver (S' : Set K) {y : K | ![y] ∈ T} := by
    change L.DefinableOver (S' : Set K) fun y : K => ![y] ∈ T
    fun_prop (disch := assumption)
  obtain ⟨E, hE, hET⟩ := exists_family_insert (hT₁.mono_dcl hS'.le)
  obtain ⟨k, hk⟩ := exists_hasIntervalComplexityLe (trace hE)
  have key : (E t).HasIntervalComplexityLe k :=
    S.subtype.forall_of_forall (P := fun x => (E x).HasIntervalComplexityLe k)
      (by rw [hrange]; exact definableOver_hasIntervalComplexityLe hE k)
      (fun s => (hasIntervalComplexityLe_preimage_iff S.subtype (by
        rw [hrange]
        exact hE.isDefinableSetOver (.const ((L.dcl K).le_closure _ s.2))) k).1 (hk s)) t
  rw [hET] at key
  have hS'₀ : Nonempty S' := ⟨⟨t, hsub (mem_insert _ _)⟩⟩
  have h := ((hasIntervalComplexityLe_preimage_iff S'.subtype (by rwa [hrange]) k).2 key)
  convert h.isFiniteUnionOfPointsAndIntervals using 1
  ext y
  have hy : S'.subtype ∘ ![y] = ![(y : K)] := by
    ext i; fin_cases i; rfl
  exact (hT' ![y]).symm.trans (iff_of_eq (congrArg (· ∈ T) hy))

/-- **O-minimality passes to elementary extensions.** Let `K` be an expansion of an ordered field
such that addition and multiplication are definable without parameters. If `K` is an elementary
extension of an o-minimal structure, then `K` is o-minimal. -/
theorem IsOMinimal.of_elementaryEmbedding {R : Type w'} [LinearOrder R] [L.Structure R]
    [L.OrderedStructure R] [L.IsOMinimal R] (j : R ↪ₑ[L] K) : L.IsOMinimal K := by
  -- every finite set is contained in an o-minimal elementary substructure
  have h₁ (C : Set K) (hC : C.Finite) :
      ∃ S : L.ElementarySubstructure K, C ⊆ S ∧ L.IsOMinimal S := by
    induction C, hC using Set.Finite.induction_on with
    | empty =>
      let e : R ≃[L] j.range := j.toEmbedding.equivRange
      exact ⟨j.range, empty_subset _, e.isOMinimal_iff.1 inferInstance⟩
    | @insert t C _ _ ih =>
      obtain ⟨S, hCS, hS⟩ := ih
      obtain ⟨S', hSS', ht, hS'⟩ := exists_isOMinimal_insert S hS t
      exact ⟨S', insert_subset ht (hCS.trans hSS'), hS'⟩
  refine isOMinimal_iff.2 fun D hD => ?_
  obtain ⟨C, -, hC⟩ := definable_iff_finitely_definable.1 hD
  obtain ⟨S, hCS, hS⟩ := h₁ C C.finite_toSet
  have hrange : Set.range S.subtype = (S : Set K) := Subtype.range_coe
  have hD' : L.IsDefinableSetOver (S : Set K) D :=
    (isDefinableSetOver_iff_definable₁.2 hC).mono hCS
  -- the set of the points of `D` in this substructure is a finite union of points and intervals
  have h₂ : (univ : Set S).Definable₁ L (S.subtype ⁻¹' D) :=
    isDefinableSetOver_iff_definable.1 (S.subtype.isDefinableSetOver_comp (A := univ)
      (S := {v : Fin 1 → K | v 0 ∈ D}) (by
        rw [image_univ, hrange]
        exact DefinableOver.comp (f := fun x => x ∈ D) hD' (.apply 0)))
  obtain ⟨k, hk⟩ := exists_hasIntervalComplexityLe_iff_isFiniteUnionOfPointsAndIntervals.2
    h₂.isFiniteUnionOfPointsAndIntervals
  obtain ⟨_, -, -⟩ := exists_field S
  exact ((hasIntervalComplexityLe_preimage_iff S.subtype (by rwa [hrange]) k).1
    hk).isFiniteUnionOfPointsAndIntervals

end FirstOrder.Language
