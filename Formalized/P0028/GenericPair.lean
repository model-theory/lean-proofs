module

public import Formalized.P0028.GenericSpace
public import Mathlib.ModelTheory.Encoding

/-!
# P0028: formulas about the pair at generic points

A point `x` of the space of generic extensions of `K` has a model `M`, which contains `K`. This file
studies the pair `(M,K)`. The elements of `M` are the values of terms, so we can define the truth of
a formula about the pair at the point `x` without the model: `P0028.GenericSpace.truthSet φ ts` is
the set of all points at which `φ` is true for the values of the terms `ts i`. These sets have the
property of Baire, and the automorphisms of `K` permute them.

A term is *small* if all elements of `K` that occur in it belong to `K₀`, also as components of the
indices of new elements. For almost all points, in the sense of Baire category, the following holds:

* no formula defines the given set `S` on the standard elements
  (`P0028.GenericSpace.eventually_residual_not_codes`);
* there are no new elements between the standard and the nonstandard elements of `K`
  (`P0028.GenericSpace.eventually_residual_not_gap`);
* a term whose value is smaller than an element of `K₀` has the same value as a small term
  (`P0028.GenericSpace.eventually_residual_initial`);
* if a formula about the pair is true for a term and for some small terms, then it is also true for
  a small term and for the same small terms (`P0028.GenericSpace.eventually_residual_exists_small`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology TopologicalSpace

namespace P0028

namespace GenericSpace

variable {L : Language.{0, 0}}

/-! ### Terms and formulas of the pair -/

/-- The term of `L` that we get from a term of the language of the pair if we replace the variables
by the terms `ts i`. -/
def subst {V : Type} {n : ℕ} (ts : Fin n → L.Term V) : (pairLang L).Term (Empty ⊕ Fin n) → L.Term V
  | .var (Sum.inr i) => ts i
  | .func (Sum.inl f) us => .func f fun i => subst ts (us i)

theorem subst_relabel {V W : Type} (g : V → W) {n : ℕ} (ts : Fin n → L.Term V) :
    ∀ t : (pairLang L).Term (Empty ⊕ Fin n),
      subst (fun i => (ts i).relabel g) t = (subst ts t).relabel g
  | .var (Sum.inr i) => rfl
  | .func (Sum.inl f) us => by
    simp only [subst, Term.relabel, subst_relabel g ts]

theorem realize_subst {V M : Type} [L.Structure M] (B : Set M) (v : V → M) {n : ℕ}
    (ts : Fin n → L.Term V) : ∀ t : (pairLang L).Term (Empty ⊕ Fin n),
      (subst ts t).realize v = @Term.realize (pairLang L) M (pairStructure B) _
        (Sum.elim default fun i => (ts i).realize v) t
  | .var (Sum.inr i) => rfl
  | .func (Sum.inl f) us => by
    simp only [subst, Term.realize, realize_subst B v ts]
    rfl

variable {app : L.Functions 2} {β : L.Term (Fin 2)} {K : Type} [L.Structure K] [LinearOrder K]

/-- The set of all points at which a formula about the pair is true, if the variables stand for the
values of the terms `ts i`. The quantifiers range over the values of all terms, and the predicate of
the pair holds for the elements of `K`. -/
def truthSet : ∀ {n : ℕ}, (pairLang L).BoundedFormula Empty n → (Fin n → L.Term (K ⊕ Index K)) →
    Set (GenericSpace app β K)
  | _, .falsum, _ => ∅
  | _, .equal t₁ t₂, ts => basicOpen ((subst ts t₁).equal (subst ts t₂))
  | _, .rel (Sum.inl R) us, ts => basicOpen (R.formula fun i => subst ts (us i))
  | _, .rel (Sum.inr PredicateRel.mem) us, ts =>
    ⋃ k : K, basicOpen ((subst ts (us 0)).equal (.var (Sum.inl k)))
  | _, .imp φ ψ, ts => (truthSet φ ts)ᶜ ∪ truthSet ψ ts
  | _, .all φ, ts => ⋂ t, truthSet φ (Fin.snoc ts t)

/-- The set of all points at which a formula about the pair is true has the property of Baire. -/
theorem baireMeasurableSet_truthSet [Countable (Σ l, L.Functions l)] [Countable K] : ∀ {n : ℕ}
    (φ : (pairLang L).BoundedFormula Empty n) (ts : Fin n → L.Term (K ⊕ Index K)),
    BaireMeasurableSet (truthSet φ ts : Set (GenericSpace app β K))
  | _, .falsum, _ => isOpen_empty.baireMeasurableSet
  | _, .equal _ _, _ => (isOpen_basicOpen _).baireMeasurableSet
  | _, .rel (Sum.inl _) _, _ => (isOpen_basicOpen _).baireMeasurableSet
  | _, .rel (Sum.inr PredicateRel.mem) _, _ =>
    .iUnion fun _ => (isOpen_basicOpen _).baireMeasurableSet
  | _, .imp φ ψ, ts =>
    (baireMeasurableSet_truthSet φ ts).compl.union (baireMeasurableSet_truthSet ψ ts)
  | _, .all φ, ts =>
    have : Countable (Index K) := inferInstanceAs (Countable {_i : K × K // _})
    .iInter fun t => baireMeasurableSet_truthSet φ (Fin.snoc ts t)

/-- Every term is the image of a term under a given automorphism of `K`. -/
theorem surjective_relabel_mapVar [L.IsOrdered] [L.OrderedStructure K] (h : K ≃[L] K) :
    Function.Surjective (Term.relabel (L := L) (mapVar h)) := fun t => by
  refine ⟨t.relabel (mapVar h.symm), (Term.relabel_relabel _ _ t).trans (.trans ?_ t.relabel_id)⟩
  refine congrArg (Term.relabel · t) (funext fun a => ?_)
  rcases a with k | i
  · exact congrArg Sum.inl (h.apply_symm_apply k)
  · exact congrArg Sum.inr (mapIndex_mapIndex_symm h i)

/-- The truth of a formula does not change if we apply an automorphism of `K` to the point and to
the terms. -/
theorem transport_mem_truthSet [L.IsOrdered] [L.OrderedStructure K] (h : K ≃[L] K)
    (x : GenericSpace app β K) : ∀ {n : ℕ} (φ : (pairLang L).BoundedFormula Empty n)
      (ts : Fin n → L.Term (K ⊕ Index K)),
      transport h x ∈ truthSet φ (fun i => (ts i).relabel (mapVar h)) ↔ x ∈ truthSet φ ts
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, ts => by
    simp only [truthSet, subst_relabel]
    refine Iff.trans (mem_basicOpen_congr fun d => ?_) (transport_mem_basicOpen_relabel h)
    simp
  | _, .rel (Sum.inl R) us, ts => by
    simp only [truthSet, subst_relabel]
    refine Iff.trans (mem_basicOpen_congr fun d => ?_) (transport_mem_basicOpen_relabel h)
    simp
  | _, .rel (Sum.inr PredicateRel.mem) us, ts => by
    simp only [truthSet, subst_relabel, Set.mem_iUnion]
    refine (h.surjective.exists.trans (exists_congr fun k => ?_))
    refine Iff.trans (mem_basicOpen_congr fun d => ?_) (transport_mem_basicOpen_relabel h)
    simp [mapVar]
  | _, .imp φ ψ, ts => by
    simp only [truthSet, Set.mem_union, Set.mem_compl_iff, transport_mem_truthSet h x φ ts,
      transport_mem_truthSet h x ψ ts]
  | _, .all φ, ts => by
    simp only [truthSet, Set.mem_iInter]
    refine ((surjective_relabel_mapVar h).forall.trans (forall_congr' fun t => ?_))
    rw [← transport_mem_truthSet h x φ (Fin.snoc ts t)]
    refine iff_of_eq (congrArg (transport h x ∈ truthSet φ ·) (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- If `M` is a model at the point `x`, then `x ∈ truthSet φ ts` means that `φ` is true in the pair
`(M,K)` for the values of the terms `ts i`. -/
theorem realize_iff_mem_truthSet {M : Type} [L.Structure M] {v : K ⊕ Index K → M}
    {x : GenericSpace app β K} (hv : IsModelAt x v) :
    ∀ {n : ℕ} (φ : (pairLang L).BoundedFormula Empty n) (ts : Fin n → L.Term (K ⊕ Index K)),
      @BoundedFormula.Realize (pairLang L) M (pairStructure (Set.range fun k => v (Sum.inl k)))
        Empty n φ default (fun i => (ts i).realize v) ↔ x ∈ truthSet φ ts
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, ts => by
    simp only [truthSet, ← hv.realize_iff, Formula.realize_equal, BoundedFormula.Realize,
      realize_subst (Set.range fun k => v (Sum.inl k))]
  | _, .rel (Sum.inl R) us, ts => by
    simp only [truthSet, ← hv.realize_iff, Formula.realize_rel, BoundedFormula.Realize,
      realize_subst (Set.range fun k => v (Sum.inl k))]
    rfl
  | _, .rel (Sum.inr PredicateRel.mem) us, ts => by
    simp only [truthSet, ← hv.realize_iff, Formula.realize_equal, BoundedFormula.Realize,
      Set.mem_iUnion, realize_subst (Set.range fun k => v (Sum.inl k)), relMap_mem_pairStructure,
      Set.mem_range, Term.realize_var, eq_comm]
  | _, .imp φ ψ, ts => by
    simp only [truthSet, Set.mem_union, Set.mem_compl_iff, BoundedFormula.Realize,
      realize_iff_mem_truthSet hv φ ts, realize_iff_mem_truthSet hv ψ ts, imp_iff_not_or]
  | _, .all φ, ts => by
    simp only [truthSet, Set.mem_iInter, BoundedFormula.Realize]
    have hs : Function.Surjective fun t : L.Term (K ⊕ Index K) => t.realize v :=
      hv.exists_realize_eq
    refine (hs.forall.trans (forall_congr' fun t => ?_))
    rw [← realize_iff_mem_truthSet hv φ (Fin.snoc ts t)]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### Small terms -/

variable [L.IsOrdered] [L.OrderedStructure K] {T : L.Theory} {K₀ : L.Substructure K}

/-- The variables that stand for elements of `K₀` or for new elements whose indices consist of
elements of `K₀`. The terms in these variables are called *small*. -/
abbrev SmallVar (K₀ : L.Substructure K) : Type :=
  {x : K // x ∈ K₀} ⊕ {i : Index K // i.1.1 ∈ K₀ ∧ i.1.2 ∈ K₀}

/-- A small term as a term. -/
def ofSmall (s : L.Term (SmallVar K₀)) : L.Term (K ⊕ Index K) :=
  s.relabel (Sum.map Subtype.val Subtype.val)

omit [L.IsOrdered] [L.OrderedStructure K] in
/-- Finitely many elements of `K₀` have an upper bound in `K₀`. -/
theorem exists_mem_forall_le (hK : IsHomogeneousPair K K₀) {n : ℕ} {m : Fin n → K}
    (hm : ∀ i, m i ∈ K₀) : ∃ m' ∈ K₀, ∀ i, m i ≤ m' := by
  obtain ⟨a, ha, -⟩ := hK.exists_nonstandard
  have : Nonempty K₀ := ⟨⟨a, ha⟩⟩
  obtain ⟨m', hm'⟩ := Finite.exists_le fun i => (⟨m i, hm i⟩ : K₀)
  exact ⟨m', m'.2, hm'⟩

/-- A small term is not changed by the automorphisms of `K` that fix sufficiently many elements of
`K₀`. -/
theorem exists_forall_relabel_ofSmall_eq (hK : IsHomogeneousPair K K₀) :
    ∀ s : L.Term (SmallVar K₀), ∃ m ∈ K₀, ∀ h : K ≃[L] K, (∀ x ≤ m, h x = x) →
      (ofSmall s).relabel (mapVar h) = ofSmall s
  | .var (Sum.inl ⟨k, hk⟩) =>
    ⟨k, hk, fun h hh => congrArg (fun x => Term.var (Sum.inl x)) (hh k le_rfl)⟩
  | .var (Sum.inr ⟨i, hi₁, hi₂⟩) => by
    refine ⟨max i.1.1 i.1.2, ?_, fun h hh => ?_⟩
    · rcases max_choice i.1.1 i.1.2 with hm | hm <;> rwa [hm]
    · exact congrArg (fun x => Term.var (Sum.inr x)) (Subtype.ext
        (Prod.ext (hh _ (le_max_left _ _)) (hh _ (le_max_right _ _))))
  | .func f us => by
    choose m hm h using fun i => exists_forall_relabel_ofSmall_eq hK (us i)
    obtain ⟨m', hm', hle⟩ := exists_mem_forall_le hK hm
    exact ⟨m', hm', fun g hg => congrArg (Term.func f) (funext fun i =>
      h i g fun x hx => hg x (hx.trans (hle i)))⟩

/-- Every term is mapped to a small term by all automorphisms of `K` that map finitely many given
elements into `K₀`. -/
theorem exists_finite_forall_relabel_eq_ofSmall (K₀ : L.Substructure K) :
    ∀ t : L.Term (K ⊕ Index K), ∃ C : Set K, C.Finite ∧ ∀ h : K ≃[L] K, (∀ x ∈ C, h x ∈ K₀) →
      ∃ s : L.Term (SmallVar K₀), t.relabel (mapVar h) = ofSmall s
  | .var (Sum.inl k) => ⟨{k}, Set.finite_singleton k, fun h hh =>
      ⟨.var (Sum.inl ⟨h k, hh k rfl⟩), rfl⟩⟩
  | .var (Sum.inr i) => ⟨{i.1.1, i.1.2}, Set.toFinite _, fun h hh =>
      ⟨.var (Sum.inr ⟨mapIndex h i, hh _ (.inl rfl), hh _ (.inr rfl)⟩), rfl⟩⟩
  | .func f us => by
    choose C hC h using fun i => exists_finite_forall_relabel_eq_ofSmall K₀ (us i)
    refine ⟨⋃ i, C i, Set.finite_iUnion hC, fun g hg => ?_⟩
    choose s hs using fun i => h i g fun x hx => hg x (Set.mem_iUnion_of_mem i hx)
    exact ⟨.func f s, congrArg (Term.func f) (funext hs)⟩

/-! ### Properties of almost all points -/

omit [L.Structure K] [L.IsOrdered] [L.OrderedStructure K] in
/-- A countable model has only countably many indices. -/
theorem countable_index [Countable K] : Countable (Index K) :=
  inferInstanceAs (Countable {_i : K × K // _})

omit [L.Structure K] [L.IsOrdered] [L.OrderedStructure K] in
/-- There are only countably many formulas with parameters from `K` and finitely many new elements.
-/
theorem countable_formula [Countable K] [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] : Countable (L.Formula ((K ⊕ Index K) ⊕ Unit)) := by
  have := countable_index (K := K)
  have : Countable L.Symbols := inferInstanceAs (Countable ((Σ l, L.Functions l) ⊕ _))
  infer_instance

/-- Lemma 5.1 of the paper: at almost all points no formula defines the set `S` on the standard
elements. -/
theorem eventually_residual_not_codes (hT : IsArithmetic T app) [K ⊨ T] [Countable K]
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] {S : Set ℕ}
    (hS : ¬ Codes L K S) :
    ∀ᵇ x : GenericSpace app hT.bound K, ∀ δ : L.Formula ((K ⊕ Index K) ⊕ Unit),
      ∃ k : K, IsStandard k ∧ ¬ (x ∈ basicOpen (δ.relabel (Sum.elim id fun _ => Sum.inl k)) ↔
        (Set.Iio k).ncard ∈ S) := by
  have := countable_formula (L := L) (K := K)
  refine eventually_countable_forall.2 fun δ => ?_
  let q (k : K) : L.Formula (K ⊕ Index K) := δ.relabel (Sum.elim id fun _ => Sum.inl k)
  refine (eventually_residual_exists_mem (Q := {r | ∃ k, IsStandard k ∧
    (((Set.Iio k).ncard ∉ S ∧ r = q k) ∨ ((Set.Iio k).ncard ∈ S ∧ r = ∼(q k)))})
    fun p hp => ?_).mono ?_
  · obtain ⟨k, hk, ⟨hkS, h⟩ | ⟨hkS, h⟩⟩ := hT.exists_isCondition_not_codes hS hp δ
    · exact ⟨_, ⟨k, hk, .inl ⟨hkS, rfl⟩⟩, h⟩
    · exact ⟨_, ⟨k, hk, .inr ⟨hkS, rfl⟩⟩, h⟩
  · rintro x ⟨_, ⟨k, hk, ⟨hkS, rfl⟩ | ⟨hkS, rfl⟩⟩, hx⟩
    · exact ⟨k, hk, fun h => hkS (h.1 hx)⟩
    · exact ⟨k, hk, fun h => mem_basicOpen_not.1 hx (h.2 hkS)⟩

/-- Lemma 5.2 of the paper: at almost all points there are no new elements between the standard and
the nonstandard elements of `K`. -/
theorem eventually_residual_not_gap (hT : IsArithmetic T app) [K ⊨ T] [Countable K]
    [Countable (Σ l, L.Functions l)] :
    ∀ᵇ x : GenericSpace app hT.bound K, ∀ t : L.Term (K ⊕ Index K),
      (∃ k : K, IsStandard k ∧ x ∈ basicOpen (t.equal (Term.var (Sum.inl k)))) ∨
        ∃ k : K, ¬ IsStandard k ∧ x ∈ basicOpen
          (Term.le ((Term.var (Sum.inl k)).relabel Sum.inl) (t.relabel Sum.inl) :
            L.BoundedFormula (K ⊕ Index K) 0) := by
  have := countable_index (K := K)
  refine eventually_countable_forall.2 fun t => ?_
  refine (eventually_residual_exists_mem (Q := {r | (∃ k : K, IsStandard k ∧
    r = t.equal (Term.var (Sum.inl k))) ∨ ∃ k : K, ¬ IsStandard k ∧
      r = (Term.le ((Term.var (Sum.inl k)).relabel Sum.inl) (t.relabel Sum.inl) :
        L.BoundedFormula (K ⊕ Index K) 0)}) fun p hp => ?_).mono ?_
  · obtain ⟨k, hk, h⟩ | ⟨k, hk, h⟩ := hT.exists_isCondition_not_gap hp t
    · exact ⟨_, .inl ⟨k, hk, rfl⟩, h⟩
    · exact ⟨_, .inr ⟨k, hk, rfl⟩, h⟩
  · rintro x ⟨_, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩, hx⟩
    · exact .inl ⟨k, hk, hx⟩
    · exact .inr ⟨k, hk, hx⟩

/-- Lemma 6.4 of the paper: at almost all points a term whose value is smaller than an element of
`K₀` has the same value as a small term. So the values of the small terms form an initial segment.
-/
theorem eventually_residual_initial (hT : IsArithmetic T app) (hK : IsHomogeneousPair K K₀) [K ⊨ T]
    [Countable K] [Countable (Σ l, L.Functions l)] :
    ∀ᵇ x : GenericSpace app hT.bound K, ∀ (t : L.Term (K ⊕ Index K)) (m : K₀),
      ∃ s : L.Term (SmallVar K₀), x ∈ basicOpen
        ((Term.lt (t.relabel Sum.inl) ((Term.var (Sum.inl (m : K))).relabel Sum.inl) :
          L.BoundedFormula (K ⊕ Index K) 0).imp (t.equal (ofSmall s))) := by
  have := countable_index (K := K)
  refine eventually_countable_forall.2 fun t => eventually_countable_forall.2 fun m => ?_
  refine (eventually_residual_exists_mem (Q := Set.range fun s : L.Term (SmallVar K₀) =>
    ((Term.lt (t.relabel Sum.inl) ((Term.var (Sum.inl (m : K))).relabel Sum.inl) :
      L.BoundedFormula (K ⊕ Index K) 0).imp (t.equal (ofSmall s)))) fun p hp => ?_).mono ?_
  · obtain ⟨C, hC, hCt⟩ := exists_finite_forall_relabel_eq_ofSmall K₀ t
    obtain ⟨h, -, hhC, hp'⟩ := hT.exists_isCondition_map hK hp t m.2 hC
    obtain ⟨s, hs⟩ := hCt h hhC
    refine ⟨_, ⟨s, rfl⟩, isCondition_mono hp' fun d hd => ?_⟩
    rw [hs] at hd
    exact Formula.realize_inf.2 ⟨(Formula.realize_inf.1 (Formula.realize_inf.1 hd).1).1,
      (Formula.realize_inf.1 hd).2⟩
  · rintro x ⟨_, ⟨s, rfl⟩, hx⟩
    exact ⟨s, hx⟩

omit [L.IsOrdered] in
/-- There are only countably many formulas about the pair. -/
theorem countable_pairFormula [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (n : ℕ) : Countable ((pairLang L).BoundedFormula Empty n) := by
  have hF (l : ℕ) : Countable (L.Functions l) := (sigma_mk_injective (i := l)).countable
  have hR (l : ℕ) : Countable (L.Relations l) := (sigma_mk_injective (i := l)).countable
  have hP (l : ℕ) : Countable (PredicateRel l) := ⟨fun _ => 0, by rintro ⟨⟩ ⟨⟩ _; rfl⟩
  have : Countable (pairLang L).Symbols :=
    inferInstanceAs (Countable ((Σ l, L.Functions l ⊕ Empty) ⊕ Σ l, L.Relations l ⊕ PredicateRel l))
  exact (sigma_mk_injective (β := fun n => (pairLang L).BoundedFormula Empty n)).countable

/-- Lemma 6.5 of the paper: at almost all points the values of the small terms satisfy the
Tarski–Vaught test for the formulas about the pair.

For the proof let `Z` be the set of all points at which this fails for the formula `φ`, the small
terms `s i` and the term `t`. Suppose that `Z` is not meager. Then there is a condition `p` such
that almost all points at which `p` is true belong to `Z`. There is an automorphism `h` of `K` that
fixes all `s i` and maps `t` to a small term, such that `p` and its image under `h` are true
together at some point. Almost all points of this kind belong to `Z` and to the image of `Z` under
`h`. But at the points of the image of `Z` the formula `φ` is true for the small term `h t`. -/
theorem eventually_residual_exists_small (hT : IsArithmetic T app) (hK : IsHomogeneousPair K K₀)
    [K ⊨ T] [Countable K] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] :
    ∀ᵇ x : GenericSpace app hT.bound K, ∀ (n : ℕ) (φ : (pairLang L).BoundedFormula Empty (n + 1))
      (s : Fin n → L.Term (SmallVar K₀)) (t : L.Term (K ⊕ Index K)),
      x ∈ truthSet φ (Fin.snoc (fun i => ofSmall (s i)) t) →
        ∃ t' : L.Term (SmallVar K₀),
          x ∈ truthSet φ (Fin.snoc (fun i => ofSmall (s i)) (ofSmall t')) := by
  have := countable_index (K := K)
  have (n : ℕ) := countable_pairFormula (L := L) (n + 1)
  refine eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun φ =>
    eventually_countable_forall.2 fun s => eventually_countable_forall.2 fun t => ?_
  let u (t : L.Term (K ⊕ Index K)) : Fin (n + 1) → L.Term (K ⊕ Index K) :=
    Fin.snoc (fun i => ofSmall (s i)) t
  let Z : Set (GenericSpace app hT.bound K) :=
    truthSet φ (u t) ∩ ⋂ t' : L.Term (SmallVar K₀), (truthSet φ (u (ofSmall t')))ᶜ
  have hZ : BaireMeasurableSet Z := (baireMeasurableSet_truthSet φ _).inter
    (.iInter fun t' => (baireMeasurableSet_truthSet φ _).compl)
  obtain ⟨U, hU, hZU⟩ := hZ.residualEq_isOpen
  have h₁ : ∀ᵇ x, x ∈ Z ↔ x ∈ U := eventuallyEqSet_iff.1 hZU
  suffices hUe : U = ∅ by
    refine h₁.mono fun x hx htx => by_contra fun hne => ?_
    have hxU := hx.1 ⟨htx, Set.mem_iInter.2 fun t' ht' => hne ⟨t', ht'⟩⟩
    rw [hUe] at hxU
    exact hxU
  by_contra hne
  obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.1 hne
  obtain ⟨_, ⟨p, rfl⟩, hyp, hpU⟩ :=
    isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hy hU
  obtain ⟨C, hC, hCt⟩ := exists_finite_forall_relabel_eq_ofSmall K₀ t
  choose m hm hms using fun i => exists_forall_relabel_ofSmall_eq hK (s i)
  obtain ⟨m', hm', hle⟩ := exists_mem_forall_le hK hm
  obtain ⟨h, hh, hhC, hp⟩ := hT.exists_isCondition_map hK (isCondition_of_mem hyp) t hm' hC
  obtain ⟨t', ht'⟩ := hCt h hhC
  have h₂ : ∀ᵇ x, (transport h).symm x ∈ Z ↔ (transport h).symm x ∈ U :=
    (tendsto_residual_of_isOpenMap (transport h).symm.continuous
      (transport h).symm.isOpenMap).eventually h₁
  obtain ⟨x, hx, h₁x, h₂x⟩ := (dense_of_mem_residual (h₁.and h₂)).inter_open_nonempty _
    (isOpen_basicOpen _) (nonempty_basicOpen hp)
  have hxp := mem_basicOpen_inf.1 (mem_basicOpen_inf.1 hx).1
  have hxZ : x ∈ Z := h₁x.2 (hpU hxp.1)
  have hyZ : (transport h).symm x ∈ Z := by
    refine h₂x.2 (hpU ((transport_mem_basicOpen_relabel h).1 ?_))
    rw [Homeomorph.apply_symm_apply]
    exact hxp.2
  have h₃ := (transport_mem_truthSet h ((transport h).symm x) φ (u t)).2 hyZ.1
  rw [Homeomorph.apply_symm_apply] at h₃
  have h₄ : (fun i => (u t i).relabel (mapVar h)) = u (ofSmall t') := by
    refine funext fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simpa [u] using ht'
    · simpa [u] using hms i h fun x hx => hh x (hx.trans (hle i))
  rw [h₄] at h₃
  exact Set.mem_iInter.1 hxZ.2 t' h₃

end GenericSpace

end P0028
