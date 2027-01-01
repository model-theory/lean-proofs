module

public import Formalized.P0028.Basic
import Formalized.Common.DefinableMap
import TauCeti.ModelTheory.Semantics

/-!
# P0028: finite conditions

Let `K` be a model of an arithmetic theory. For all `b, e ∈ K` such that `e` is nonstandard we want
to add a new element `d` to `K` such that the set `{app d j : j < e}` contains all elements of `K`
below `b`. The pairs `(b,e)` are the *indices* (`P0028.Index`). This file treats the formulas about
such new elements that are consistent, the *conditions* (`P0028.IsCondition`). They are described
inside `K`: the formula can be satisfied in `K` together with any finitely many requirements on each
of the new elements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028

/-! ### Definable sets in models of arithmetic theories -/

section Definable

variable {L : Language.{0, 0}} {M : Type} [L.Structure M]

/-- The value of a term depends definably on the values of the variables. -/
private theorem definableMap_realize_term {α : Type} (t : L.Term α) :
    L.DefinableMap M fun v : α → M => t.realize v := by
  induction t with
  | var a => exact .apply a
  | func f ts ih =>
    intro ι _ p hp
    exact (Set.DefinableFun.of_empty (.fun_symbol f)).comp fun i => ih i ι p hp

/-- The truth of a formula depends definably on the values of the variables. -/
private theorem definableMap_realize_formula {α : Type} (φ : L.Formula α) :
    L.DefinableMap M fun v : α → M => φ.Realize v := by
  classical
  let ψ : L.Formula φ.freeVarFinset := φ.restrictFreeVar _root_.id
  have h : L.DefinableMap M fun v : φ.freeVarFinset → M => ψ.Realize v :=
    definableMap_iff_definable.2 <| Set.Definable.mono
      (Set.empty_definable_iff.2 ⟨ψ, rfl⟩) (Set.empty_subset _)
  have e : (fun v : α → M => φ.Realize v) = fun v => ψ.Realize fun i => v i :=
    funext fun v => propext (BoundedFormula.realize_restrictFreeVar (f := _root_.id)
      (v := fun i : φ.freeVarFinset => v i) v fun _ => rfl).symm
  rw [e]
  exact h.comp (g := fun (v : α → M) (i : φ.freeVarFinset) => v i) (by fun_prop)

/-- The value of a term depends only on the values of the variables that occur in it. -/
private theorem realize_congr_varFinset {α : Type} [DecidableEq α] {t : L.Term α} {v v' : α → M}
    (h : Set.EqOn v v' t.varFinset) : t.realize v = t.realize v' := by
  rw [← Term.realize_restrictVar' subset_rfl (v := v),
    ← Term.realize_restrictVar' subset_rfl (v := v'),
    show v ∘ Subtype.val = v' ∘ Subtype.val from funext fun x => h x.property]

/-- The value of a function symbol depends definably on the arguments. -/
private theorem definableMap_ap {X : Type*} [DefinableSpace L M X] (app : L.Functions 2)
    {f g : X → M} (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => ap app (f x) (g x) :=
  (definableMap_realize_term (Term.func app Term.var)).comp (g := fun x => ![f x, g x])
    (by fun_prop)

end Definable

attribute [local fun_prop] definableMap_realize_term definableMap_ap

section Standard

variable {M : Type} [LinearOrder M] {x y : M}

/-- The standard elements form an initial segment. -/
private theorem IsStandard.of_le (hy : IsStandard y) (h : x ≤ y) : IsStandard x :=
  hy.subset (Set.Iio_subset_Iio h)

/-- Every standard element is smaller than every nonstandard element. -/
private theorem IsStandard.lt (hx : IsStandard x) (hy : ¬ IsStandard y) : x < y :=
  lt_of_not_ge fun h => hy (hx.of_le h)

/-- For a finite set `s` and a nonempty set `B` there is an element of `B` that is at least as large
as all elements of `s ∩ B`. -/
private theorem exists_mem_forall_le {s B : Set M} (hs : s.Finite) (hB : B.Nonempty) :
    ∃ m ∈ B, ∀ x ∈ s, x ∈ B → x ≤ m := by
  have := (hs.inter_of_left B).to_subtype
  have := hB.to_subtype
  obtain ⟨m, hm⟩ := Finite.exists_le fun x : ↥(s ∩ B) => (⟨x, x.2.2⟩ : B)
  exact ⟨m, m.2, fun x hx hxB => hm ⟨x, hx, hxB⟩⟩

end Standard

/-! ### Conditions -/

/-- The indices of the new elements: pairs `(b,e)` of elements of `K` such that `e` is nonstandard.
-/
def Index (K : Type) [Preorder K] : Type :=
  {i : K × K // ¬ IsStandard i.2}

variable {L : Language.{0, 0}} [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}
  {K : Type} [L.Structure K] [LinearOrder K]

/-- The family `d` satisfies the requirements `F`, finitely many for every index: for every index
`(b,e)` the element `d (b,e)` is smaller than the bound `β(b,e)`, and every element of the finite
set `F (b,e)` that is smaller than `b` has the form `app (d (b,e)) j` with `j < e`. -/
structure IsSolution (app : L.Functions 2) (β : L.Term (Fin 2)) (F : Index K → Finset K)
    (d : Index K → K) : Prop where
  /-- The elements are bounded. -/
  lt_bound (i : Index K) : d i < β.realize ![i.1.1, i.1.2]
  /-- The required elements occur. -/
  exists_ap (i : Index K) {k : K} (hk : k ∈ F i) (hkb : k < i.1.1) : ∃ j < i.1.2, ap app (d i) j = k

omit [L.IsOrdered] in
/-- A solution for more requirements is a solution for fewer requirements. -/
theorem IsSolution.mono {β : L.Term (Fin 2)} {F F' : Index K → Finset K} {d : Index K → K}
    (hd : IsSolution app β F d) (h : ∀ i, F' i ⊆ F i) : IsSolution app β F' d :=
  ⟨hd.lt_bound, fun i _ hk => hd.exists_ap i (h i hk)⟩

/-- A formula about finitely many new elements, with parameters from `K`, is a **condition** if it
can be satisfied together with any requirements, finitely many for every index. -/
def IsCondition (app : L.Functions 2) (β : L.Term (Fin 2)) (p : L.Formula (K ⊕ Index K)) : Prop :=
  ∀ F : Index K → Finset K, ∃ d : Index K → K, IsSolution app β F d ∧ p.Realize (Sum.elim id d)

omit [L.IsOrdered] in
/-- The conjunction of `p` and `q` is not a condition if and only if there are requirements,
finitely many for every index, such that `p` implies `¬ q` for all their solutions. -/
private theorem not_isCondition_inf_iff {β : L.Term (Fin 2)} {p q : L.Formula (K ⊕ Index K)} :
    ¬ IsCondition app β (p ⊓ q) ↔ ∃ F, ∀ d, IsSolution app β F d →
      p.Realize (Sum.elim id d) → ¬ q.Realize (Sum.elim id d) := by
  simp [IsCondition]

/-- An automorphism of `K` acts on the indices. -/
def mapIndex [L.OrderedStructure K] (h : K ≃[L] K) (i : Index K) : Index K :=
  ⟨(h i.1.1, h i.1.2), fun hi => i.2 (hi.of_map h)⟩

omit [L.IsOrdered] [LinearOrder K] in
private theorem map_realize (h : K ≃[L] K) (t : L.Term (Fin 2)) (x y : K) :
    h (t.realize ![x, y]) = t.realize ![h x, h y] := by
  rw [← HomClass.realize_term]
  exact congrArg (t.realize ·) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

omit [L.IsOrdered] [LinearOrder K] in
private theorem map_ap (h : K ≃[L] K) (x y : K) : h (ap app x y) = ap app (h x) (h y) :=
  map_realize h (Term.func app Term.var) x y

private theorem mapIndex_symm_mapIndex [L.OrderedStructure K] (h : K ≃[L] K) (i : Index K) :
    mapIndex h.symm (mapIndex h i) = i :=
  Subtype.ext (Prod.ext (h.symm_apply_apply _) (h.symm_apply_apply _))

private theorem mapIndex_mapIndex_symm [L.OrderedStructure K] (h : K ≃[L] K) (i : Index K) :
    mapIndex h (mapIndex h.symm i) = i :=
  Subtype.ext (Prod.ext (h.apply_symm_apply _) (h.apply_symm_apply _))

/-- An automorphism of `K` acts on the variables, which stand for elements of `K` and for new
elements. -/
def mapVar [L.OrderedStructure K] (h : K ≃[L] K) : K ⊕ Index K → K ⊕ Index K :=
  Sum.map h (mapIndex h)

namespace IsArithmetic

variable [L.OrderedStructure K] [K ⊨ T] (hT : IsArithmetic T app)

include hT

/-- Every nonempty definable set has a least element. -/
private theorem exists_least_of_definableMap {P : K → Prop} (hP : L.DefinableMap K P)
    (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1
    (definableMap_iff_definable.1 (hP.comp (.apply ())))
  have h' (x) : P x ↔ φ.Realize (Sum.elim (↑) fun _ : Unit => x) := by
    simpa using Set.ext_iff.1 hφ fun _ => x
  obtain ⟨f, hf⟩ := hT.exists_least φ
  obtain ⟨x, hx⟩ := h
  exact ⟨f.realize (↑), (h' _).2 (hf K _ x ((h' x).1 hx)).1, fun y hy =>
    (hf K _ y ((h' y).1 hy)).2⟩

/-- If a definable relation has a value for every `i < b`, then a sequence of such values has a
code. -/
private theorem exists_code_of_definableMap {R : K → K → Prop}
    (hR : L.DefinableMap K fun p : K × K => R p.1 p.2) {b : K} (h : ∀ i < b, ∃ y, R i y) :
    ∃ s, ∀ i < b, R i (ap app s i) := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1
    (definableMap_iff_definable.1 (hR.comp (g := fun v : Fin 2 → K => (v 0, v 1)) (by fun_prop)))
  have h' (x y) : R x y ↔ φ.Realize (Sum.elim (↑) ![x, y]) := by
    simpa using Set.ext_iff.1 hφ ![x, y]
  obtain ⟨s, hs⟩ := hT.exists_code K φ (↑) b (by simpa [h'] using h)
  exact ⟨s, by simpa [h'] using hs⟩

/-- There are standard elements with arbitrarily many elements below them. -/
private theorem exists_isStandard_le_ncard (n : ℕ) :
    ∃ r : K, IsStandard r ∧ n ≤ (Set.Iio r).ncard := by
  induction n with
  | zero =>
    obtain ⟨f, -⟩ := hT.exists_least (α := Empty) ⊤
    obtain ⟨x, -, hx⟩ := hT.exists_least_of_definableMap (K := K) (.const_prop True)
      ⟨f.realize Empty.elim, trivial⟩
    have h : Set.Iio x = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hy.not_ge (hx y trivial)
    exact ⟨x, by simp [IsStandard, h], by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hn⟩ := ih
    obtain ⟨z, hz, hz'⟩ := hT.exists_least_of_definableMap (P := fun y => r < y) (by fun_prop)
      (hT.exists_gt K r)
    have h : Set.Iio z = insert r (Set.Iio r) := by
      ext x
      rw [Set.insert_Iio, Set.mem_Iio, Set.mem_Iic]
      exact ⟨fun hx => le_of_not_gt fun hrx => hx.not_ge (hz' x hrx), fun hx => hx.trans_lt hz⟩
    refine ⟨z, by rw [IsStandard, h]; exact hr.insert r, ?_⟩
    rw [h, Set.ncard_insert_of_notMem (by simp) hr]
    lia

/-- A nonstandard element is not the least one, and its predecessor is nonstandard. -/
private theorem exists_lt_not_isStandard {x : K} (hx : ¬ IsStandard x) :
    ∃ y < x, ¬ IsStandard y := by
  obtain ⟨z, hz⟩ : (Set.Iio x).Nonempty := Set.Infinite.nonempty hx
  obtain ⟨y, hy, hy'⟩ := hT.exists_pred K hz
  refine ⟨y, hy, fun h => hx ((h.insert y).subset fun w hw => ?_)⟩
  rcases (hy' w hw).eq_or_lt with h | h
  · exact .inl h
  · exact .inr h

/-- Let `G` be a nonempty finite set that has at most as many elements as there are elements below
`r`. Then `G` is the set of all entries of a sequence of length `r`. -/
private theorem exists_ap_finset {G : Finset K} (hG : G.Nonempty) {r : K}
    (h : (G : Set K).encard ≤ (Set.Iio r).encard) :
    ∃ u, (∀ i < r, ap app u i ∈ G) ∧ ∀ k ∈ G, ∃ i < r, ap app u i = k := by
  obtain ⟨g, hg⟩ := hG
  have : Nonempty K := ⟨g⟩
  obtain ⟨j, hj, hj'⟩ := G.finite_toSet.exists_injOn_of_encard_le h
  obtain ⟨u, hu⟩ := hT.exists_code_of_definableMap (b := r)
    (R := fun i y : K => (∃ k : G, y = k) ∧ ∀ k : G, i = j k → y = k) (by fun_prop) fun i hi => by
      by_cases hi : ∃ k ∈ G, i = j k
      · obtain ⟨k, hk, rfl⟩ := hi
        exact ⟨k, ⟨⟨k, hk⟩, rfl⟩, fun k' hk' => hj' hk k'.2 hk'⟩
      · exact ⟨g, ⟨⟨g, hg⟩, rfl⟩, fun k hk => (hi ⟨k, k.2, hk⟩).elim⟩
  refine ⟨u, fun i hi => ?_, fun k hk => ⟨j k, hj hk, (hu _ (hj hk)).2 ⟨k, hk⟩ rfl⟩⟩
  obtain ⟨k, hk⟩ := (hu i hi).1
  exact hk ▸ k.2

/-- Requirements, finitely many for every index, can always be satisfied. -/
theorem exists_isSolution (F : Index K → Finset K) :
    ∃ d : Index K → K, IsSolution app hT.bound F d := by
  have h (i : Index K) : ∃ d < hT.bound.realize ![i.1.1, i.1.2],
      ∀ k ∈ F i, k < i.1.1 → ∃ j < i.1.2, ap app d j = k := by
    rcases ((F i).filter (· < i.1.1)).eq_empty_or_nonempty with hG | hG
    · obtain ⟨d, hd⟩ := hT.exists_lt_bound' i.1.1 i.1.2
      exact ⟨d, hd, fun k hk hkb => (Finset.filter_eq_empty_iff.1 hG hk hkb).elim⟩
    · obtain ⟨u, hu, hu'⟩ := hT.exists_ap_finset hG (r := i.1.2)
        (by rw [Set.Infinite.encard_eq i.2]; exact le_top)
      obtain ⟨s, hs, hs'⟩ := hT.exists_lt_bound fun j hj => (Finset.mem_filter.1 (hu j hj)).2
      refine ⟨s, hs, fun k hk hkb => ?_⟩
      obtain ⟨j, hj, rfl⟩ := hu' k (Finset.mem_filter.2 ⟨hk, hkb⟩)
      exact ⟨j, hj, hs' j hj⟩
  choose d hd hd' using h
  exact ⟨d, hd, hd'⟩

/-- **Lists of requirements.** Let `ψ` be a formula about the new elements with one more variable
`x`. We say that `ψ(x)` is forced if there are requirements, finitely many for every index, such
that all their solutions satisfy `ψ(x)`. There is a definable relation `R` between elements of `K`
such that `ψ(x)` is forced if and only if `R r x` holds for some standard element `r`.

Here `R r x` says that some list of requirements of length `r` has only solutions that satisfy
`ψ(x)`. Such a list is a family of elements `u i` of `K`, for the finitely many indices `i = (b,e)`
that occur in `ψ`. It requires that the entries of `u i` at the places below `r` are entries of the
new element `d i`, as far as they are smaller than `b`. -/
private theorem exists_lists (ψ : L.Formula ((K ⊕ Index K) ⊕ Unit)) :
    ∃ R : K → K → Prop, L.DefinableMap K (fun q : K × K => R q.1 q.2) ∧ ∀ x,
      (∃ F, ∀ d, IsSolution app hT.bound F d →
        ψ.Realize (Sum.elim (Sum.elim id d) fun _ => x)) ↔ ∃ r, IsStandard r ∧ R r x := by
  classical
  -- The set of the indices that occur in `ψ`.
  let J : Set (Index K) := {i | Sum.inl (Sum.inr i) ∈ ψ.freeVarFinset}
  have hJ : Finite J := (ψ.freeVarFinset.finite_toSet.preimage
    (Sum.inl_injective.comp Sum.inr_injective).injOn).to_subtype
  have hcongr (x : K) {d d' : Index K → K} (h : ∀ i ∈ J, d i = d' i)
      (hd : ψ.Realize (Sum.elim (Sum.elim id d) fun _ => x)) :
      ψ.Realize (Sum.elim (Sum.elim id d') fun _ => x) := by
    refine (BoundedFormula.realize_congr_freeVarFinset ?_ _).1 hd
    rintro ((a | i) | _) hi
    exacts [rfl, h i hi, rfl]
  -- Extend a family with indices in `J` to all indices. The other values do not matter.
  let extend (d : J → K) (i : Index K) : K := if h : i ∈ J then d ⟨i, h⟩ else i.1.1
  have hext : L.DefinableMap K extend := .pi fun i => by
    by_cases h : i ∈ J
    · simpa [extend, h] using DefinableMap.apply _
    · simpa [extend, h] using DefinableMap.const _
  refine ⟨fun r x => ∃ u : J → K, ∀ d : J → K,
    (∀ i : J, d i < hT.bound.realize ![i.1.1.1, i.1.1.2] ∧
      ∀ l < r, ap app (u i) l < i.1.1.1 → ∃ j < i.1.1.2, ap app (d i) j = ap app (u i) l) →
    ψ.Realize (Sum.elim (Sum.elim id (extend d)) fun _ => x), ?_, fun x => ⟨?_, ?_⟩⟩
  · have h : L.DefinableMap K fun q : (J → K) × K =>
        ψ.Realize (Sum.elim (Sum.elim id (extend q.1)) fun _ => q.2) :=
      (definableMap_realize_formula ψ).comp
        (g := fun (q : (J → K) × K) => Sum.elim (Sum.elim id (extend q.1)) fun _ => q.2) <|
        .pi <| by
          rintro ((a | i) | _)
          exacts [.const a, (DefinableMap.apply i).comp (hext.comp .fst), .snd]
    have h' : L.DefinableMap K fun q : ((K × K) × (J → K)) × (J → K) =>
        ψ.Realize (Sum.elim (Sum.elim id (extend q.2)) fun _ => q.1.1.2) :=
      h.comp (g := fun q : ((K × K) × (J → K)) × (J → K) => (q.2, q.1.1.2)) (by fun_prop)
    fun_prop
  · rintro ⟨F, hF⟩
    -- A standard length `r` that is long enough for the requirements with an index in `J`.
    obtain ⟨n, hn⟩ := Finite.exists_le fun i : J => (F i).card
    obtain ⟨r, hr, hnr⟩ := hT.exists_isStandard_le_ncard (K := K) n
    have hu (i : J) : ∃ u, ∀ k ∈ F i, ∃ l < r, ap app u l = k := by
      rcases (F i).eq_empty_or_nonempty with hG | hG
      · exact ⟨r, by simp [hG]⟩
      · refine (hT.exists_ap_finset hG (r := r) ?_).imp fun _ h => h.2
        rw [Set.encard_coe_eq_coe_finsetCard, ← Set.Finite.cast_ncard_eq hr]
        exact_mod_cast (hn i).trans hnr
    choose u hu using hu
    obtain ⟨d₀, hd₀⟩ := hT.exists_isSolution F
    refine ⟨r, hr, u, fun d hd => ?_⟩
    refine hcongr x (d := fun i => if h : i ∈ J then d ⟨i, h⟩ else d₀ i)
      (fun i hi => by simp [extend, hi]) (hF _ ⟨fun i => ?_, fun i k hk hkb => ?_⟩)
    · by_cases hi : i ∈ J
      · simpa [hi] using (hd ⟨i, hi⟩).1
      · simpa [hi] using hd₀.lt_bound i
    · by_cases hi : i ∈ J
      · obtain ⟨l, hl, rfl⟩ := hu ⟨i, hi⟩ k hk
        simpa [hi] using (hd ⟨i, hi⟩).2 l hl hkb
      · simpa [hi] using hd₀.exists_ap i hk hkb
  · rintro ⟨r, hr, u, hu⟩
    refine ⟨fun i => if h : i ∈ J then hr.toFinset.image (ap app (u ⟨i, h⟩)) else ∅,
      fun d hd => ?_⟩
    refine hcongr x (d := extend fun i => d i) (fun i hi => by simp [extend, hi])
      (hu _ fun i => ⟨hd.lt_bound i, fun l hl hlb => hd.exists_ap i ?_ hlb⟩)
    simpa using ⟨l, hr.mem_toFinset.2 hl, rfl⟩

/-- **The new elements do not code `S`** (Lemma 5.1 of the paper). Let `δ` be a formula with one
more variable. Every condition has an extension which says that `δ` does not define `S` on the
standard elements. -/
theorem exists_isCondition_not_codes {S : Set ℕ} (hS : ¬ Codes L K S)
    {p : L.Formula (K ⊕ Index K)} (hp : IsCondition app hT.bound p)
    (δ : L.Formula ((K ⊕ Index K) ⊕ Unit)) :
    ∃ x : K, IsStandard x ∧
      (((Set.Iio x).ncard ∉ S ∧
          IsCondition app hT.bound (p ⊓ δ.relabel (Sum.elim id fun _ => Sum.inl x))) ∨
        ((Set.Iio x).ncard ∈ S ∧
          IsCondition app hT.bound (p ⊓ ∼(δ.relabel (Sum.elim id fun _ => Sum.inl x))))) := by
  classical
  by_contra h
  -- `R₁ r x` and `R₂ r x` say that a list of length `r` forces `δ(x)` or `¬ δ(x)`.
  obtain ⟨R₁, hR₁, h₁⟩ := hT.exists_lists (K := K) ((p.relabel Sum.inl).imp δ)
  obtain ⟨R₂, hR₂, h₂⟩ := hT.exists_lists (K := K) ((p.relabel Sum.inl).imp ∼δ)
  have e (x : K) (d : Index K → K) :
      (δ.relabel (Sum.elim id fun _ => Sum.inl x)).Realize (Sum.elim id d) ↔
        δ.Realize (Sum.elim (Sum.elim id d) fun _ => x) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    rfl
  simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_relabel, Sum.elim_comp_inl]
    at h₁ h₂
  have h₁' {x : K} (hx : IsStandard x) (hxS : (Set.Iio x).ncard ∈ S) :
      ∃ r, IsStandard r ∧ R₁ r x := by
    simpa [e, h₁] using not_isCondition_inf_iff.1 fun h' => h ⟨x, hx, .inr ⟨hxS, h'⟩⟩
  have h₂' {x : K} (hx : IsStandard x) (hxS : (Set.Iio x).ncard ∉ S) :
      ∃ r, IsStandard r ∧ R₂ r x := by
    simpa [e, h₂] using not_isCondition_inf_iff.1 fun h' => h ⟨x, hx, .inl ⟨hxS, h'⟩⟩
  -- Two lists of standard length do not force `δ(x)` and `¬ δ(x)`.
  have h₃ {x r r' : K} (hr : IsStandard r) (hr' : IsStandard r') (h : R₁ r x) (h' : R₂ r' x) :
      False := by
    obtain ⟨F₁, hF₁⟩ := (h₁ x).2 ⟨r, hr, h⟩
    obtain ⟨F₂, hF₂⟩ := (h₂ x).2 ⟨r', hr', h'⟩
    obtain ⟨d, hd, hpd⟩ := hp fun i => F₁ i ∪ F₂ i
    exact hF₂ d (hd.mono fun _ => Finset.subset_union_right) hpd
      (hF₁ d (hd.mono fun _ => Finset.subset_union_left) hpd)
  refine hS ⟨{x | ∃ r, R₁ r x ∧ ∀ r' ≤ r, ¬ R₂ r' x}, definableMap_iff_definable₁.1 ?_,
    fun x hx => ⟨?_, fun hxS => ?_⟩⟩
  · fun_prop
  · rintro ⟨r, hr, hr'⟩
    by_contra hxS
    obtain ⟨r₀, h₀, h₀'⟩ := h₂' hx hxS
    exact hr' r₀ (h₀.lt fun h => h₃ h h₀ hr h₀').le h₀'
  · obtain ⟨r, hr, hr'⟩ := h₁' hx hxS
    exact ⟨r, hr', fun r' hle h => h₃ hr (hr.of_le hle) hr' h⟩

/-- **There are no new elements between the standard and the nonstandard elements of `K`** (Lemma
5.2 of the paper). Every condition has an extension which says that the value of a given term is a
standard element of `K`, or that it is at least some nonstandard element of `K`. -/
theorem exists_isCondition_not_gap {p : L.Formula (K ⊕ Index K)}
    (hp : IsCondition app hT.bound p) (t : L.Term (K ⊕ Index K)) :
    (∃ x : K, IsStandard x ∧
      IsCondition app hT.bound (p ⊓ t.equal (Term.var (Sum.inl x)))) ∨
    ∃ k : K, ¬ IsStandard k ∧ IsCondition app hT.bound
      (p ⊓ (Term.le ((Term.var (Sum.inl k)).relabel Sum.inl) (t.relabel Sum.inl) :
        L.BoundedFormula (K ⊕ Index K) 0)) := by
  classical
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  -- The formula `δ(k)` says that `t < k`, and `R r k` says that a list of length `r` forces it.
  let δ : L.Formula ((K ⊕ Index K) ⊕ Unit) :=
    Term.lt (t.relabel (Sum.inl ∘ Sum.inl)) (Term.var (Sum.inl (Sum.inr ())))
  have hδ (k : K) (d : Index K → K) : δ.Realize (Sum.elim (Sum.elim id d) fun _ => k) ↔
      t.realize (Sum.elim id d) < k := by
    refine Term.realize_lt.trans ?_
    rw [Term.realize_relabel]
    rfl
  obtain ⟨R, hR, hR'⟩ := hT.exists_lists (K := K) ((p.relabel Sum.inl).imp δ)
  simp only [Formula.realize_imp, Formula.realize_relabel, Sum.elim_comp_inl, hδ] at hR'
  have h₁' (x : K) (hx : IsStandard x) : ∃ F, ∀ d, IsSolution app hT.bound F d →
      p.Realize (Sum.elim id d) → t.realize (Sum.elim id d) ≠ x := by
    simpa using not_isCondition_inf_iff.1 (h₁ x hx)
  have h₂' {m : K} (hm : ¬ IsStandard m) (k : K) (hk : m ≤ k) : ∃ r < k, R r k := by
    have hk' : ¬ IsStandard k := fun h => hm (h.of_le hk)
    obtain ⟨r, hr, hr'⟩ := (hR' k).1 <| by
      simpa [Formula.Realize] using not_isCondition_inf_iff.1 (h₂ k hk')
    exact ⟨r, hr.lt hk', hr'⟩
  -- If all elements of `K` are standard, then there are no new elements.
  obtain ⟨k₀, hk₀⟩ : ∃ k : K, ¬ IsStandard k := by
    by_contra! hs
    have : IsEmpty (Index K) := ⟨fun i => i.2 (hs _)⟩
    obtain ⟨d₀, -, -⟩ := hp fun _ => ∅
    refine h₁ (t.realize (Sum.elim id d₀)) (hs _) fun F => ?_
    obtain ⟨d, hd, hpd⟩ := hp F
    exact ⟨d, hd, Formula.realize_inf.2 ⟨hpd, by simp [Subsingleton.elim d d₀]⟩⟩
  -- The least element `m` such that every `k ≥ m` satisfies `R r k` for some `r < k` is standard.
  obtain ⟨m, hm, hm'⟩ := hT.exists_least_of_definableMap
    (P := fun m => ∀ k, m ≤ k → ∃ r < k, R r k) (by fun_prop) ⟨k₀, h₂' hk₀⟩
  have hms : IsStandard m := by
    by_contra hms
    obtain ⟨y, hy, hy'⟩ := hT.exists_lt_not_isStandard hms
    exact hy.not_ge (hm' y (h₂' hy'))
  -- So some requirements force `t < m`, and other ones force `t ≠ x` for all `x < m`.
  obtain ⟨r, hr, hr'⟩ := hm m le_rfl
  obtain ⟨F, hF⟩ := (hR' m).2 ⟨r, hms.of_le hr.le, hr'⟩
  choose! F' hF' using h₁'
  obtain ⟨d, hd, hpd⟩ := hp fun i => F i ∪ hms.toFinset.biUnion fun x => F' x i
  have hdm := hF d (hd.mono fun _ => Finset.subset_union_left) hpd
  exact hF' _ (hms.of_le hdm.le) d (hd.mono fun i => (Finset.subset_biUnion_of_mem (F' · i)
    (hms.mem_toFinset.2 hdm)).trans Finset.subset_union_right) hpd rfl

omit [K ⊨ T] in
/-- **A condition is compatible with its images** (Lemma 6.3 of the paper). Let `p` be a condition,
let `t` be a term, let `m` be an element of `K₀`, and let `C` be a finite subset of `K`. There is an
automorphism `h` of `K` that fixes all elements up to `m` and maps `C` into `K₀`, such that the
conjunction of `p`, of its image under `h` and of the following statement is a condition: if the
value of `t` is smaller than `m`, then `t` has the same value as its image. -/
theorem exists_isCondition_map {K₀ : L.Substructure K} (hK : IsHomogeneousPair K K₀)
    {p : L.Formula (K ⊕ Index K)} (hp : IsCondition app hT.bound p) (t : L.Term (K ⊕ Index K))
    {m : K} (hm : m ∈ K₀) {C : Set K} (hC : C.Finite) :
    ∃ h : K ≃[L] K, (∀ x ≤ m, h x = x) ∧ (∀ x ∈ C, h x ∈ K₀) ∧
      IsCondition app hT.bound (p ⊓ p.relabel (mapVar h) ⊓
        ((Term.lt (t.relabel Sum.inl) ((Term.var (Sum.inl m)).relabel Sum.inl) :
          L.BoundedFormula (K ⊕ Index K) 0).imp (t.equal (t.relabel (mapVar h))))) := by
  classical
  -- The set `J` of the indices that occur in `p` or in `t`, and the set `C'` that contains `C` and
  -- the components of these indices.
  let J : Set (Index K) := {i | Sum.inr i ∈ p.freeVarFinset ∨ Sum.inr i ∈ t.varFinset}
  have hJ : J.Finite := (p.freeVarFinset.finite_toSet.preimage Sum.inr_injective.injOn).union
    (t.varFinset.finite_toSet.preimage Sum.inr_injective.injOn)
  let C' : Set K := C ∪ ((fun i => i.1.1) '' J ∪ (fun i => i.1.2) '' J)
  have hC' : C'.Finite := hC.union ((hJ.image _).union (hJ.image _))
  have hJC {i : Index K} (hi : i ∈ J) : i.1.1 ∈ C' ∧ i.1.2 ∈ C' :=
    ⟨.inr (.inl ⟨i, hi, rfl⟩), .inr (.inr ⟨i, hi, rfl⟩)⟩
  -- An element `m'` of `K₀` that is at least `m`, at least all elements of `C' ∩ K₀`, and at least
  -- all bounds of the elements with an index in `J` that belong to `K₀`.
  let β (i : Index K) : K := hT.bound.realize ![i.1.1, i.1.2]
  obtain ⟨m', hm'₀, hm'⟩ := exists_mem_forall_le (B := K₀)
    ((hC'.union (hJ.image β)).insert m) ⟨m, hm⟩
  obtain ⟨h, hfix, hh⟩ := hK.exists_equiv m' hm'₀ C' hC'
  have hmm' : m ≤ m' := hm' m (.inl rfl) hm
  refine ⟨h, fun x hx => hfix x (hx.trans hmm'), fun x hx => hh x (.inl hx), fun F => ?_⟩
  -- If `i` and `h i` both belong to `J`, then `h` fixes `i` and all elements below its bound.
  have key {i : Index K} (hi : i ∈ J) (hi' : mapIndex h i ∈ J) :
      mapIndex h i = i ∧ ∀ x < β i, h x = x := by
    have hb : i.1.1 ∈ K₀ ∧ h i.1.1 = i.1.1 := by
      have := h.injective (hfix _ (hm' _ (.inr (.inl (hJC hi').1)) (hh _ (hJC hi).1)))
      exact ⟨this ▸ hh _ (hJC hi).1, this⟩
    have he : i.1.2 ∈ K₀ ∧ h i.1.2 = i.1.2 := by
      have := h.injective (hfix _ (hm' _ (.inr (.inl (hJC hi').2)) (hh _ (hJC hi).2)))
      exact ⟨this ▸ hh _ (hJC hi).2, this⟩
    refine ⟨Subtype.ext (Prod.ext hb.2 he.2), fun x hx => hfix x (hx.le.trans ?_)⟩
    exact hm' _ (.inr (.inr ⟨i, hi, rfl⟩))
      (Term.realize_mem _ _ (Fin.forall_fin_two.2 ⟨hb.1, he.1⟩))
  -- The new solution `d` is the old one, `d₀`, at the indices in `J`, and the image of `d₀` under
  -- `h` at all other indices.
  obtain ⟨d₀, hd₀, hpd₀⟩ := hp fun i => F i ∪ (F (mapIndex h i)).image h.symm
  let d (i : Index K) : K := if i ∈ J then d₀ i else h (d₀ (mapIndex h.symm i))
  have hdJ {i : Index K} (hi : i ∈ J) : d i = d₀ i := ite_eq_left hi
  have hdh {i : Index K} (hi : i ∈ J) : d (mapIndex h i) = h (d₀ i) := by
    by_cases hi' : mapIndex h i ∈ J
    · rw [(key hi hi').1, hdJ hi, (key hi hi').2 _ (hd₀.lt_bound i)]
    · simp [d, hi', mapIndex_symm_mapIndex]
  have hv : ∀ x, (x ∈ p.freeVarFinset ∨ x ∈ t.varFinset) →
      Sum.elim id d x = Sum.elim id d₀ x ∧ Sum.elim id d (mapVar h x) = h (Sum.elim id d₀ x) := by
    rintro (a | i) hi
    exacts [⟨rfl, rfl⟩, ⟨hdJ hi, hdh hi⟩]
  refine ⟨d, ⟨fun i => ?_, fun i k hk hkb => ?_⟩, ?_⟩
  · by_cases hi : i ∈ J
    · exact hdJ hi ▸ hd₀.lt_bound i
    · have := HomClass.strictMono h (hd₀.lt_bound (mapIndex h.symm i))
      simpa [d, hi, mapIndex, map_realize] using this
  · by_cases hi : i ∈ J
    · exact hdJ hi ▸ hd₀.exists_ap i (Finset.mem_union_left _ hk) hkb
    · obtain ⟨j, hj, hj'⟩ := hd₀.exists_ap (mapIndex h.symm i) (k := h.symm k)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by rwa [mapIndex_mapIndex_symm])))
        (HomClass.strictMono h.symm hkb)
      refine ⟨h j, by simpa [mapIndex] using HomClass.strictMono h hj, ?_⟩
      rw [show d i = h (d₀ (mapIndex h.symm i)) from ite_eq_right hi, ← map_ap, hj',
        h.apply_symm_apply]
  · refine Formula.realize_inf.2 ⟨Formula.realize_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact (BoundedFormula.realize_congr_freeVarFinset (fun x hx => (hv x (.inl hx)).1) _).2 hpd₀
    · rw [Formula.realize_relabel]
      exact (BoundedFormula.realize_congr_freeVarFinset (fun x hx => (hv x (.inl hx)).2) _).2
        ((StrongHomClass.realize_formula h p).2 hpd₀)
    · have e₁ : t.realize (Sum.elim id d) = t.realize (Sum.elim id d₀) :=
        realize_congr_varFinset fun x hx => (hv x (.inr hx)).1
      have e₂ : (t.relabel (mapVar h)).realize (Sum.elim id d) =
          h (t.realize (Sum.elim id d₀)) := by
        rw [Term.realize_relabel, ← HomClass.realize_term]
        exact realize_congr_varFinset fun x hx => (hv x (.inr hx)).2
      rw [Formula.realize_imp]
      intro hlt
      replace hlt : t.realize (Sum.elim id d) < m := by simpa [Formula.Realize] using hlt
      rw [Formula.realize_equal, e₂, ← e₁, hfix _ (hlt.le.trans hmm')]

omit [K ⊨ T] in
/-- The value of a term that mentions only elements and indices in `K₀` is smaller than an element
of `K₀`, for all values of the new elements below their bounds. -/
theorem exists_forall_realize_lt [K ⊨ T] {K₀ : L.Substructure K} (hK : IsHomogeneousPair K K₀)
    (t : L.Term ({x : K // x ∈ K₀} ⊕ {i : Index K // i.1.1 ∈ K₀ ∧ i.1.2 ∈ K₀})) :
    ∃ m ∈ K₀, ∀ d : Index K → K, (∀ i, d i < hT.bound.realize ![i.1.1, i.1.2]) →
      t.realize (Sum.elim (fun x => x.1) fun i => d i.1) < m := by
  classical
  -- The new elements with an index in `K₀` have bounds in `K₀`. So all values of `t` belong to
  -- `K₀`, and they are smaller than every element `m₁` outside `K₀`.
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ ∉ K₀ := by
    by_contra! h
    exact hK.ne_top (eq_top_iff.2 fun x _ => h x)
  have hlt (d : Index K → K) (hd : ∀ i, d i < hT.bound.realize ![i.1.1, i.1.2]) :
      t.realize (Sum.elim (fun x => x.1) fun i => d i.1) < m₁ := by
    refine lt_of_not_ge fun h => hm₁ (hK.isLowerSet h (Term.realize_mem _ _ ?_))
    rintro (x | i)
    · exact x.2
    · exact hK.isLowerSet (hd i.1).le (Term.realize_mem _ _ (Fin.forall_fin_two.2 i.2))
  -- An automorphism `h` that fixes all elements that occur in `t` and maps `m₁` into `K₀`.
  obtain ⟨x₀, hx₀, -⟩ := hK.exists_nonstandard
  obtain ⟨m₀, hm₀, hle⟩ := exists_mem_forall_le (B := K₀)
    ((t.varFinset.finite_toSet.image (Sum.elim (fun x => x.1) fun i => i.1.1.1)).union
      (t.varFinset.finite_toSet.image (Sum.elim (fun x => x.1) fun i => i.1.1.2))) ⟨x₀, hx₀⟩
  obtain ⟨h, hfix, hh⟩ := hK.exists_equiv m₀ hm₀ {m₁} (Set.finite_singleton _)
  refine ⟨h m₁, hh m₁ rfl, fun d hd => ?_⟩
  -- Apply `h` to the value of `t` at the preimage of `d` under `h`.
  have hd' (i : Index K) : h.symm (d (mapIndex h i)) < hT.bound.realize ![i.1.1, i.1.2] := by
    simpa [map_realize, mapIndex] using HomClass.strictMono h.symm (hd (mapIndex h i))
  have := HomClass.strictMono h (hlt _ hd')
  rw [← HomClass.realize_term] at this
  refine (realize_congr_varFinset ?_).trans_lt this
  rintro (x | i) hi
  · exact (hfix _ (hle _ (.inl ⟨_, hi, rfl⟩) x.2)).symm
  · have hi' : mapIndex h i.1 = i.1 := Subtype.ext (Prod.ext
      (hfix _ (hle _ (.inl ⟨_, hi, rfl⟩) i.2.1)) (hfix _ (hle _ (.inr ⟨_, hi, rfl⟩) i.2.2)))
    simp [hi']

end IsArithmetic

end P0028
