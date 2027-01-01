module

public import Formalized.P0028.TablesDefinable

/-!
# P0028: truth tables in simple extensions

Let `P 0, P 1, …` be a sequence of formulas in one variable such that `P (n + 1)` holds for `z` if
and only if there is a `y` such that `R(z,y)` holds and `P n` does not hold for `y`. For example,
the truth of sentences with `n` alternations of quantifiers can be described by formulas of this
form. A *table* below `a` is an element `s` that codes the truth values of the formulas `P n` at all
places `z ≤ a`, for all natural numbers `n`. Here `n` stands for the element with exactly `n`
predecessors.

Let `M` be an uncountable model in which there are only countably many elements below every element,
and let `N` be an elementary extension of `M` that is generated over `M` by one element, which is
smaller than some element of `M`. If `N` has a table below every element of `M`, then so has `M`
(`P0028.IsArithmetic.exists_table`). These are Steps 2 to 5 in the proof of Theorem 9.1 of the
paper. In Step 5 we use overspill in the place of a definition by recursion in `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028

namespace Tables

variable {L : Language.{0, 0}} {M N : Type} [L.Structure M] [L.Structure N]

/-! ### Standard elements -/

section Standard

variable [LinearOrder M]

/-- The least element is standard and has no predecessors. -/
theorem isStandard_of_forall_le {o : M} (h : ∀ y, o ≤ y) :
    IsStandard o ∧ (Set.Iio o).ncard = 0 := by
  have : Set.Iio o = ∅ := Set.eq_empty_of_forall_notMem fun y hy => (h y).not_gt hy
  rw [IsStandard, this]
  exact ⟨Set.finite_empty, Set.ncard_empty M⟩

/-- If `x` is the successor of a standard element `z`, then `x` is standard and has one predecessor
more than `z`. -/
theorem isStandard_of_lt {x z : M} (hzx : z < x) (h : ∀ y < x, y ≤ z) (hz : IsStandard z) :
    IsStandard x ∧ (Set.Iio x).ncard = (Set.Iio z).ncard + 1 := by
  have : Set.Iio x = insert z (Set.Iio z) := by
    ext y
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    exact ⟨fun hy => (h y hy).eq_or_lt, fun hy => hy.elim (fun e => e ▸ hzx) fun hy => hy.trans hzx⟩
  rw [IsStandard, this]
  exact ⟨hz.insert z, Set.ncard_insert_of_notMem (lt_irrefl z) hz⟩

theorem isStandard_of_le {x y : M} (hxy : x ≤ y) (hy : IsStandard y) : IsStandard x :=
  Set.Finite.subset hy (Set.Iio_subset_Iio hxy)

theorem lt_of_isStandard {x m : M} (hx : IsStandard x) (hm : ¬ IsStandard m) : x < m :=
  lt_of_not_ge fun h => hm (isStandard_of_le h hx)

/-- An uncountable order has a nonstandard element, because a standard element is determined by the
number of its predecessors. -/
theorem exists_not_isStandard [Uncountable M] : ∃ e : M, ¬ IsStandard e := by
  by_contra! h
  have : StrictMono fun x : M => (Set.Iio x).ncard := fun x y hxy =>
    Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hxy) (h y)
  exact not_countable this.injective.countable

/-- Suppose that there are only countably many elements below every element. Then every uncountable
set contains an upper bound of any given countable set. -/
theorem exists_mem_forall_lt (hM : ∀ a : M, (Set.Iio a).Countable) {S C : Set M}
    (hS : ¬ S.Countable) (hC : C.Countable) : ∃ b ∈ S, ∀ x ∈ C, x < b := by
  by_contra! h
  refine hS ((hC.biUnion fun x _ => (hM x).insert x).mono fun b hb => ?_)
  obtain ⟨x, hx, hbx⟩ := h b hb
  exact Set.mem_biUnion hx hbx.eq_or_lt

end Standard

/-! ### Definable sets in models of arithmetic theories -/

section Arithmetic

variable [L.IsOrdered] {T : L.Theory} {app : L.Functions 2} (hT : IsArithmetic T app) [M ⊨ T]
  [LinearOrder M] [L.OrderedStructure M]

include hT

/-- Every nonempty definable set has a least element. -/
theorem exists_least {Q : M → Prop} (hQ : IsDefinable L fun v : Unit → M => Q (v ())) {y : M}
    (hy : Q y) : ∃ x, Q x ∧ ∀ z, Q z → x ≤ z := by
  obtain ⟨φ, hφ, -⟩ := hQ
  obtain ⟨f, hf⟩ := hT.exists_least φ
  exact ⟨f.realize id, (hφ _).1 (hf M id y ((hφ _).2 hy)).1,
    fun z hz => (hf M id z ((hφ _).2 hz)).2⟩

/-- There is a least element. -/
theorem exists_forall_le [Nonempty M] : ∃ o : M, ∀ y, o ≤ y := by
  obtain ⟨o, -, ho⟩ := exists_least (M := M) hT (Q := fun x => x ≤ x) (by same_formula)
    (le_refl (Classical.arbitrary M))
  exact ⟨o, fun y => ho y le_rfl⟩

/-- Induction for standard elements. -/
theorem standard_induction {C : M → Prop} (h0 : ∀ o, (∀ y, o ≤ y) → C o)
    (hs : ∀ z x, IsStandard z → z < x → (∀ y < x, y ≤ z) → C z → C x) :
    ∀ x, IsStandard x → C x := by
  intro x
  generalize hn : (Set.Iio x).ncard = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    intro hx
    by_cases hx0 : ∀ y, x ≤ y
    · exact h0 x hx0
    push Not at hx0
    obtain ⟨y, hy⟩ := hx0
    obtain ⟨z, hz, hz'⟩ := hT.exists_pred M hy
    have hzs : IsStandard z := isStandard_of_le hz.le hx
    exact hs z x hzs hz hz' (ih _ (hn ▸ Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hz) hx) z rfl hzs)

/-- **Overspill.** If there is a nonstandard element, then every definable set that contains all
standard elements contains a nonstandard element. -/
theorem overspill {Q : M → Prop} (hQ : IsDefinable L fun v : Unit → M => Q (v ()))
    (h : ∀ x, IsStandard x → Q x) {e : M} (he : ¬ IsStandard e) : ∃ m, ¬ IsStandard m ∧ Q m := by
  by_cases hq : Q e
  · exact ⟨e, he, hq⟩
  obtain ⟨x, hx, hmin⟩ := exists_least hT (Q := fun x => ¬ Q x) hQ.not hq
  have hxs : ¬ IsStandard x := fun hs => hx (h x hs)
  obtain ⟨y, hy⟩ : ∃ y, y < x := by
    by_contra! hne
    exact hxs (isStandard_of_forall_le hne).1
  obtain ⟨z, hz, hz'⟩ := hT.exists_pred M hy
  exact ⟨z, fun hzs => hxs (isStandard_of_lt hz hz' hzs).1,
    by_contra fun hzq => (hmin z hzq).not_gt hz⟩

/-- Definable functions on bounded intervals have codes. -/
theorem exists_code {R : M → M → Prop} (hR : IsDefinable L fun v : Fin 2 → M => R (v 0) (v 1))
    {e : M} (h : ∀ i < e, ∃ y, R i y) : ∃ c : M, ∀ i < e, R i (ap app c i) := by
  obtain ⟨φ, hφ, -⟩ := hR
  obtain ⟨c, hc⟩ := hT.exists_code M φ id e fun i hi => (h i hi).imp fun y => (hφ ![i, y]).2
  exact ⟨c, fun i hi => (hφ ![i, ap app c i]).1 (hc i hi)⟩

/-- Definable functions from `[0,e)` to `[0,b)` have codes below a bound that depends only on `b`
and `e`. -/
theorem exists_code_lt {R : M → M → Prop} (hR : IsDefinable L fun v : Fin 2 → M => R (v 0) (v 1))
    {b e : M} (h : ∀ i < e, ∃ y < b, R i y) :
    ∃ c < hT.bound.realize ![b, e], ∀ i < e, R i (ap app c i) := by
  obtain ⟨u, hu⟩ := exists_code hT (R := fun i y => y < b ∧ R i y) (.and (by same_formula) hR) h
  obtain ⟨c, hc, hcu⟩ := hT.exists_lt_bound fun i hi => (hu i hi).1
  exact ⟨c, hc, fun i hi => by rw [hcu i hi]; exact (hu i hi).2⟩

/-- The restriction of any function to the elements up to a standard element has a code. -/
theorem exists_code_of_isStandard [Nonempty M] (g : M → M) :
    ∀ m, IsStandard m → ∃ c : M, ∀ x ≤ m, ap app c x = g x := by
  refine standard_induction hT (fun o ho => ?_) fun z m _ hzm hz ih => ?_
  · obtain ⟨e, he⟩ := hT.exists_gt M o
    obtain ⟨c, hc⟩ := exists_code hT (R := fun _ y => y = g o) (e := e) (by same_formula)
      fun i _ => ⟨_, rfl⟩
    exact ⟨c, fun x hx => by rw [hx.antisymm (ho x), hc o he]⟩
  · obtain ⟨c, hc⟩ := ih
    obtain ⟨e, he⟩ := hT.exists_gt M m
    obtain ⟨c', hc'⟩ := exists_code hT (e := e)
      (R := fun x y => (x = m ∧ y = g m) ∨ (x ≠ m ∧ y = ap app c x)) (by same_formula)
      fun i _ => by
        by_cases him : i = m
        · exact ⟨_, Or.inl ⟨him, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨him, rfl⟩⟩
    refine ⟨c', fun x hx => ?_⟩
    obtain ⟨rfl, h⟩ | ⟨h, h'⟩ := hc' x (hx.trans_lt he)
    · exact h
    · rw [h', hc x (hz x (hx.lt_of_ne h))]

end Arithmetic

/-! ### Step 2: two bounds with the same comparisons -/

/-- The truth value of the formula `E` at the place `(t(i), x, z)`, where `t` is a term with the
parameters `q`. We think of `t(i)` as a table, and of `z` as a place in the row `x` of this table.
-/
abbrev Entry {κ : Type} (E : L.Formula (Fin 3)) (q : κ → M) (t : L.Term (κ ⊕ Unit)) (i x z : M) :
    Prop :=
  E.Realize ![t.realize (Sum.elim q fun _ => i), x, z]

/-- For every `a ∈ M` let a family of tables with the parameters `i < d` be given, by a term `t a`.
Then there are an `a`, larger than a given element, and a `b`, larger than all elements that are
definable from `a`, with the following property. If the tables of the family for `a` with the
parameters `i` and `j` have the same row `x` up to `a`, then the tables of the family for `b` with
the parameters `i` and `j` have the same row `x` up to `b`. -/
theorem exists_same_comparisons [L.IsOrdered] [Countable (Σ l, L.Functions l)] {T : L.Theory}
    {app : L.Functions 2} (hT : IsArithmetic T app) [M ⊨ T] [LinearOrder M] [L.OrderedStructure M]
    [Uncountable M] (hM : ∀ a : M, (Set.Iio a).Countable) (E : L.Formula (Fin 3))
    (t : M → L.Term (M ⊕ Unit)) (d a₀ : M) :
    ∃ a b : M, a₀ < a ∧ (∀ f : L.Term Unit, f.realize (fun _ => a) < b) ∧
      ∀ x < d, ∀ i < d, ∀ j < d,
        (∀ z ≤ a, (Entry E id (t a) i x z ↔ Entry E id (t a) j x z)) →
          ∀ z ≤ b, (Entry E id (t b) i x z ↔ Entry E id (t b) j x z) := by
  -- `K a x i y`: here `y` is the least parameter that gives the same row `x` as `i`
  let K (a x i y : M) : Prop := (∀ z ≤ a, (Entry E id (t a) y x z ↔ Entry E id (t a) i x z)) ∧
    ∀ y' < y, ¬ ∀ z ≤ a, (Entry E id (t a) y' x z ↔ Entry E id (t a) i x z)
  -- a code `c a` for the function that maps `(x,i)` to `y`; the bound does not depend on `a`
  have hK (a : M) : ∃ c < hT.bound.realize ![hT.bound.realize ![d, d], d],
      ∀ x < d, ∀ i < d, K a x i (ap app (ap app c x) i) := by
    refine exists_code_lt hT (R := fun x c => ∀ i < d, K a x i (ap app c i)) (by same_formula)
      fun x _ => ?_
    refine exists_code_lt hT (R := fun i y => K a x i y) (by same_formula) fun i hi => ?_
    obtain ⟨y, hy, hy'⟩ := exists_least hT
      (Q := fun y => ∀ z ≤ a, (Entry E id (t a) y x z ↔ Entry E id (t a) i x z)) (by same_formula)
      (y := i) fun z _ => Iff.rfl
    exact ⟨y, (hy' i fun z _ => Iff.rfl).trans_lt hi, hy, fun y' h h' => (hy' y' h').not_gt h⟩
  choose c hc hcK using hK
  -- uncountably many elements `a` have the same code `u`
  obtain ⟨u, hu⟩ : ∃ u, ¬ (c ⁻¹' {u}).Countable := by
    by_contra! h
    have := (hM (hT.bound.realize ![hT.bound.realize ![d, d], d])).biUnion fun u _ => h u
    exact Set.not_countable_univ (this.mono fun a _ => Set.mem_biUnion (hc a) rfl)
  obtain ⟨a, ha, haa⟩ := exists_mem_forall_lt hM hu (Set.countable_singleton a₀)
  obtain ⟨b, hb, hbb⟩ := exists_mem_forall_lt hM hu
    (Set.countable_range fun f : L.Term Unit => f.realize fun _ => a)
  refine ⟨a, b, haa a₀ rfl, fun f => hbb _ ⟨f, rfl⟩, fun x hx i hi j hj hij z hz => ?_⟩
  have hai := hcK a x hx i hi
  have haj := hcK a x hx j hj
  have hbi := hcK b x hx i hi
  have hbj := hcK b x hx j hj
  rw [show c a = u from ha] at hai haj
  rw [show c b = u from hb] at hbi hbj
  have h : ap app (ap app u x) i = ap app (ap app u x) j := by
    refine le_antisymm (not_lt.1 fun h => hai.2 _ h fun z hz => ?_)
      (not_lt.1 fun h => haj.2 _ h fun z hz => ?_)
    · exact (haj.1 z hz).trans (hij z hz).symm
    · exact (hai.1 z hz).trans (hij z hz)
  rw [← hbi.1 z hz, h, hbj.1 z hz]

/-! ### Step 3: common parameters

Let `φ` be one of the formulas `P n`. We say that the parameter `i` gives the *right row* `x` up to
`a` if for all `z ≤ a` the entry of the table `t(i)` at the place `z` in the row `x` is true if and
only if `φ` holds for `z`. -/

section Transfer

variable [L.IsOrdered] {T : L.Theory} {app : L.Functions 2} [LinearOrder M] [L.OrderedStructure M]
  [LinearOrder N] [L.OrderedStructure N] (J : M ↪ₑ[L] N)

/-- An elementary embedding maps a standard element to a standard element with the same number of
predecessors. -/
theorem isStandard_map (hT : IsArithmetic T app) [M ⊨ T] : ∀ x : M, IsStandard x →
    IsStandard (J x) ∧ (Set.Iio (J x)).ncard = (Set.Iio x).ncard := by
  refine standard_induction hT (fun o ho => ?_) fun z x hz hzx h ih => ?_
  · have ho' : ∀ y, J o ≤ y := (SameFormula.transfer J (by same_formula)).1 ho
    have := isStandard_of_forall_le ho'
    exact ⟨this.1, this.2.trans (isStandard_of_forall_le ho).2.symm⟩
  · have h' : ∀ y < J x, y ≤ J z := (SameFormula.transfer J (by same_formula)).1 h
    have := isStandard_of_lt (HomClass.strictMono J hzx) h' ih.1
    exact ⟨this.1, by rw [this.2, ih.2, (isStandard_of_lt hzx h hz).2]⟩

variable {J} {w : N} {d : M} {E : L.Formula (Fin 3)} {t t' : L.Term (M ⊕ Unit)}
  {φ : L.Formula (Fin 1)} {a b x : M}

/-- If the parameter `w ∈ N` gives the right row `x` up to `a`, then so does a parameter in `M`. -/
theorem exists_correct (hw : w < J d)
    (h : ∀ z ≤ J a, (Entry E J t w (J x) z ↔ φ.Realize ![z])) :
    ∃ i < d, ∀ z ≤ a, (Entry E id t i x z ↔ φ.Realize ![z]) := by
  have : ∃ i < J d, ∀ z ≤ J a, (Entry E J t i (J x) z ↔ φ.Realize ![z]) := ⟨w, hw, h⟩
  exact (SameFormula.transfer J (by same_formula)).2 this

/-- If a parameter in `M` gives the right row `x` up to `a`, then it gives also the right row `x` up
to `b`, because this is true for the parameter `w ∈ N`. -/
theorem correct_of_correct (hw : w < J d)
    (ha : ∀ z ≤ J a, (Entry E J t w (J x) z ↔ φ.Realize ![z]))
    (hb : ∀ z ≤ J b, (Entry E J t' w (J x) z ↔ φ.Realize ![z]))
    (hab : ∀ i < d, ∀ j < d, (∀ z ≤ a, (Entry E id t i x z ↔ Entry E id t j x z)) →
      ∀ z ≤ b, (Entry E id t' i x z ↔ Entry E id t' j x z)) :
    ∀ i < d, (∀ z ≤ a, (Entry E id t i x z ↔ φ.Realize ![z])) →
      ∀ z ≤ b, (Entry E id t' i x z ↔ φ.Realize ![z]) := by
  have hab' : ∀ i < J d, ∀ j < J d,
      (∀ z ≤ J a, (Entry E J t i (J x) z ↔ Entry E J t j (J x) z)) →
        ∀ z ≤ J b, (Entry E J t' i (J x) z ↔ Entry E J t' j (J x) z) :=
    (SameFormula.transfer J (by same_formula)).1 hab
  have : ∀ i < J d, (∀ z ≤ J a, (Entry E J t i (J x) z ↔ φ.Realize ![z])) →
      ∀ z ≤ J b, (Entry E J t' i (J x) z ↔ φ.Realize ![z]) := fun i hi h z hz =>
    (hab' i hi w hw (fun z hz => (h z hz).trans (ha z hz).symm) z hz).trans (hb z hz)
  exact (SameFormula.transfer J (by same_formula)).2 this

end Transfer

/-! ### Step 4: from one row to the next -/

/-- Let `b` be larger than all elements that are definable from `a`, and let `z ≤ a`. If there is a
`y` such that `R(z,y)` holds and `φ` does not hold for `y`, then there is such a `y` with `y ≤ b`.
-/
theorem exists_le_of_exists [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}
    (hT : IsArithmetic T app) [M ⊨ T] [LinearOrder M] [L.OrderedStructure M] [Uncountable M]
    (hM : ∀ a : M, (Set.Iio a).Countable) (R : L.Formula (Fin 2)) (φ : L.Formula (Fin 1)) {a b : M}
    (hab : ∀ f : L.Term Unit, f.realize (fun _ => a) < b) {z : M} (hz : z ≤ a)
    (h : ∃ y, R.Realize ![z, y] ∧ ¬ φ.Realize ![y]) :
    ∃ y ≤ b, R.Realize ![z, y] ∧ ¬ φ.Realize ![y] := by
  -- some `u` is a bound for all `z ≤ a`, because there are only countably many `z ≤ a`
  let Q (u : M) : Prop := ∀ z ≤ a, (∃ y, R.Realize ![z, y] ∧ ¬ φ.Realize ![y]) →
    ∃ y ≤ u, R.Realize ![z, y] ∧ ¬ φ.Realize ![y]
  obtain ⟨u, hu⟩ : ∃ u, Q u := by
    choose! g hg using fun (z : M) (h : ∃ y, R.Realize ![z, y] ∧ ¬ φ.Realize ![y]) => h
    obtain ⟨u, -, hu⟩ := exists_mem_forall_lt hM Set.not_countable_univ
      (((hM a).insert a).image g)
    exact ⟨u, fun z hz h => ⟨g z, (hu _ ⟨z, hz.eq_or_lt, rfl⟩).le, hg z h⟩⟩
  -- the least such `u` is definable from `a`
  obtain ⟨χ, hχ, -⟩ : SameFormula L (fun _ : Unit => a) (fun _ : Unit => a)
    (fun v : Unit → M => Q (v ())) fun v => Q (v ()) := by same_formula
  obtain ⟨f, hf⟩ := hT.exists_least χ
  have := (hχ fun _ => f.realize fun _ => a).1 (hf M (fun _ => a) u ((hχ fun _ => u).2 hu)).1
  obtain ⟨y, hy, hy'⟩ := this z hz h
  exact ⟨y, hy.trans (hab f).le, hy'⟩

/-! ### Step 5: a recursion in `M` -/

section Recursion

variable [L.IsOrdered] {T : L.Theory} {app : L.Functions 2} [LinearOrder M] [L.OrderedStructure M]

variable (app) in
/-- A formula which says that the entry of `s` at the place `(x,z)` is the least element. -/
theorem exists_formula_least : ∃ φ : L.Formula (Fin 3), ∀ s x z : M,
    φ.Realize ![s, x, z] ↔ ∀ u, ap app (ap app s x) z ≤ u := by
  obtain ⟨ψ, hψ, -⟩ : SameFormula L (Empty.elim : Empty → M) (Empty.elim : Empty → M)
    (fun v : Fin 3 → M => ∀ u, ap app (ap app (v 0) (v 1)) (v 2) ≤ u)
    fun v : Fin 3 → M => ∀ u, ap app (ap app (v 0) (v 1)) (v 2) ≤ u := by same_formula
  refine ⟨ψ.relabel (Sum.elim Empty.elim id), fun s x z => ?_⟩
  rw [Formula.realize_relabel]
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (hψ ![s, x, z])
  ext (k | k)
  · exact k.elim
  · rfl

variable (hT : IsArithmetic T app) [M ⊨ T]

include hT

/-- Suppose that for every natural number `n` there is a parameter `i < d` that gives the right row
`n` up to `a`, and that such parameters give also the right row `n` up to `b`, with the term `t'` in
the place of `t`. Then there is a sequence `s` whose entries at the natural numbers are such
parameters. For the proof we write down a condition on the entries of `s` at `n` and at `n + 1`. For
every standard `m` some sequence satisfies it up to `m`, and so this is true for a nonstandard `m`.
-/
theorem exists_sequence {P : ℕ → L.Formula (Fin 1)} {R : L.Formula (Fin 2)}
    (hP : ∀ (n : ℕ) (z : M),
      (P (n + 1)).Realize ![z] ↔ ∃ y, R.Realize ![z, y] ∧ ¬ (P n).Realize ![y])
    {E : L.Formula (Fin 3)} {t t' : L.Term (M ⊕ Unit)} {a b d e : M} (he : ¬ IsStandard e)
    (hab : ∀ n, ∀ z ≤ a, (∃ y, R.Realize ![z, y] ∧ ¬ (P n).Realize ![y]) →
      ∃ y ≤ b, R.Realize ![z, y] ∧ ¬ (P n).Realize ![y])
    (h₁ : ∀ x, IsStandard x →
      ∃ i < d, ∀ z ≤ a, (Entry E id t i x z ↔ (P (Set.Iio x).ncard).Realize ![z]))
    (h₂ : ∀ x, IsStandard x → ∀ i < d,
      (∀ z ≤ a, (Entry E id t i x z ↔ (P (Set.Iio x).ncard).Realize ![z])) →
        ∀ z ≤ b, (Entry E id t' i x z ↔ (P (Set.Iio x).ncard).Realize ![z])) :
    ∃ s : M, ∀ x, IsStandard x →
      ∀ z ≤ a, (Entry E id t (ap app s x) x z ↔ (P (Set.Iio x).ncard).Realize ![z]) := by
  have : Nonempty M := ⟨a⟩
  obtain ⟨o, ho⟩ := exists_forall_le (M := M) hT
  -- if `x'` is the successor of `x`, then the row `x` up to `b` determines the row `x'` up to `a`
  have step : ∀ x x', IsStandard x → x < x' → (∀ y < x', y ≤ x) → ∀ i < d,
      (∀ z ≤ a, (Entry E id t i x z ↔ (P (Set.Iio x).ncard).Realize ![z])) → ∀ z ≤ a,
        ((P (Set.Iio x').ncard).Realize ![z] ↔
          ∃ y ≤ b, R.Realize ![z, y] ∧ ¬ Entry E id t' i x y) := by
    intro x x' hx hxx' h' i hi hc z hz
    rw [(isStandard_of_lt hxx' h' hx).2, hP]
    constructor
    · intro h
      obtain ⟨y, hyb, hy, hy'⟩ := hab _ z hz h
      exact ⟨y, hyb, hy, fun h => hy' ((h₂ x hx i hi hc y hyb).1 h)⟩
    · rintro ⟨y, hyb, hy, hy'⟩
      exact ⟨y, hy, fun h => hy' ((h₂ x hx i hi hc y hyb).2 h)⟩
  -- `Q m`: there is a sequence that satisfies the recursion up to `m`
  let Q (m : M) : Prop := ∃ s : M,
    (ap app s o < d ∧ ∀ z ≤ a, (Entry E id t (ap app s o) o z ↔ (P 0).Realize ![z])) ∧
      ∀ x < m, ∀ x' ≤ m, x < x' → (∀ y < x', y ≤ x) → ap app s x' < d ∧
        ∀ z ≤ a, (Entry E id t (ap app s x') x' z ↔
          ∃ y ≤ b, R.Realize ![z, y] ∧ ¬ Entry E id t' (ap app s x) x y)
  have hQ : ∀ m, IsStandard m → Q m := by
    choose! g hg hg' using h₁
    intro m hm
    obtain ⟨s, hs⟩ := exists_code_of_isStandard hT g m hm
    refine ⟨s, ?_, fun x hxm x' hxm' hxx' h' => ?_⟩
    · obtain ⟨hos, ho0⟩ := isStandard_of_forall_le ho
      rw [hs o (ho m)]
      exact ⟨hg o hos, by simpa only [ho0] using hg' o hos⟩
    · have hx := isStandard_of_le hxm.le hm
      have hx' := isStandard_of_le hxm' hm
      rw [hs x hxm.le, hs x' hxm']
      exact ⟨hg x' hx', fun z hz => (hg' x' hx' z hz).trans
        (step x x' hx hxx' h' _ (hg x hx) (hg' x hx) z hz)⟩
  -- by overspill there is a sequence that satisfies the recursion for all natural numbers
  obtain ⟨m, hm, s, hs0, hs⟩ := overspill hT (Q := Q) (by same_formula) hQ he
  have key : ∀ x, IsStandard x → ap app s x < d ∧
      ∀ z ≤ a, (Entry E id t (ap app s x) x z ↔ (P (Set.Iio x).ncard).Realize ![z]) := by
    refine standard_induction hT (fun o' ho' => ?_) fun x x' hx hxx' h' ih => ?_
    · rw [(isStandard_of_forall_le ho').2, (ho' o).antisymm (ho o')]
      exact hs0
    · have hx' := (isStandard_of_lt hxx' h' hx).1
      have := hs x (lt_of_isStandard hx hm) x' (lt_of_isStandard hx' hm).le hxx' h'
      exact ⟨this.1, fun z hz =>
        (this.2 z hz).trans (step x x' hx hxx' h' _ ih.1 ih.2 z hz).symm⟩
  exact ⟨s, fun x hx => (key x hx).2⟩

/-- The table that consists of the rows `x < e` up to `a` of the tables with the parameters `s x`
has a code. -/
theorem exists_table_code (E : L.Formula (Fin 3)) (t : L.Term (M ⊕ Unit)) (s a e : M) :
    ∃ c : M, ∀ x < e, ∀ z < a,
      ((∀ u, ap app (ap app c x) z ≤ u) ↔ Entry E id t (ap app s x) x z) := by
  have : Nonempty M := ⟨a⟩
  obtain ⟨o, ho⟩ := exists_forall_le (M := M) hT
  obtain ⟨o', ho'⟩ := hT.exists_gt M o
  refine exists_code hT (R := fun x c => ∀ z < a,
    ((∀ u, ap app c z ≤ u) ↔ Entry E id t (ap app s x) x z)) (by same_formula) fun x _ => ?_
  refine exists_code hT (R := fun z y => (∀ u, y ≤ u) ↔ Entry E id t (ap app s x) x z)
    (by same_formula) fun z _ => ?_
  by_cases h : Entry E id t (ap app s x) x z
  · exact ⟨o, iff_of_true ho h⟩
  · exact ⟨o', iff_of_false (fun h' => (h' o).not_gt ho') h⟩

end Recursion

end Tables

/-! ### The theorem -/

open Tables

variable {L : Language.{0, 0}} [L.IsOrdered] [Countable (Σ l, L.Functions l)] {T : L.Theory}
  {app : L.Functions 2}

/-- **Truth tables** (Steps 2 to 5 in the proof of Theorem 9.1 of the paper). Let `M` be an
uncountable model of an arithmetic theory in which there are only countably many elements below
every element. Let `N` be an elementary extension of `M` in which every element is the value of a
term at elements of `M` and one element `w`, and suppose that `w` is smaller than an element of `M`.

Let `P 0, P 1, …` be formulas such that `P (n + 1)` holds for `z` if and only if there is a `y` such
that `R(z,y)` holds and `P n` does not hold for `y`. Suppose that for every `a ∈ M` there is an
`s ∈ N` such that for all natural numbers `n` and all `z ≤ a` the formula `E(s,n,z)` is true if and
only if `P n` holds for `z`. Here `n` stands for the element with exactly `n` predecessors. Then
there are such elements also in `M`, for another formula `E'`. -/
theorem IsArithmetic.exists_table (hT : IsArithmetic T app) {M N : Type} [L.Structure M] [M ⊨ T]
    [LinearOrder M] [L.OrderedStructure M] [L.Structure N] [LinearOrder N] [L.OrderedStructure N]
    [Uncountable M] (hM : ∀ a : M, (Set.Iio a).Countable) (J : M ↪ₑ[L] N) {w : N} {d : M}
    (hw : w < J d)
    (hN : ∀ x : N, ∃ t : L.Term (M ⊕ Unit), t.realize (Sum.elim J fun _ => w) = x)
    {P : ℕ → L.Formula (Fin 1)} {R : L.Formula (Fin 2)}
    (hP : ∀ (n : ℕ) (z : M),
      (P (n + 1)).Realize ![z] ↔ ∃ y, R.Realize ![z, y] ∧ ¬ (P n).Realize ![y])
    {E : L.Formula (Fin 3)}
    (hE : ∀ a : M, ∃ s : N, ∀ x : N, IsStandard x → ∀ z ≤ J a,
      (E.Realize ![s, x, z] ↔ (P (Set.Iio x).ncard).Realize ![z])) :
    ∃ E' : L.Formula (Fin 3), ∀ a : M, ∃ s : M, ∀ x : M, IsStandard x → ∀ z ≤ a,
      (E'.Realize ![s, x, z] ↔ (P (Set.Iio x).ncard).Realize ![z]) := by
  -- we may assume that `d` is nonstandard
  obtain ⟨d', hd', hwd⟩ : ∃ d' : M, ¬ IsStandard d' ∧ w < J d' := by
    by_cases h : IsStandard d
    · obtain ⟨e, he⟩ := exists_not_isStandard (M := M)
      exact ⟨e, he, hw.trans (HomClass.strictMono J (lt_of_isStandard h he))⟩
    · exact ⟨d, h, hw⟩
  -- the tables in `N` are values of terms at `w`
  choose S hS using hE
  choose τ hτ using hN
  have ht (a x : M) (hx : IsStandard x) (z : N) (hz : z ≤ J a) :
      Entry E J (τ (S a)) w (J x) z ↔ (P (Set.Iio x).ncard).Realize ![z] := by
    obtain ⟨hx', hx''⟩ := isStandard_map J hT x hx
    rw [Entry, hτ, hS a (J x) hx' z hz, hx'']
  obtain ⟨E', hE'⟩ := exists_formula_least (M := M) app
  refine ⟨E', fun a₀ => ?_⟩
  obtain ⟨a, b, haa, hab, hcomp⟩ := exists_same_comparisons hT hM E (fun a => τ (S a)) d' a₀
  obtain ⟨s, hs⟩ := exists_sequence hT hP hd'
    (fun n z hz => exists_le_of_exists hT hM R (P n) hab hz)
    (fun x hx => exists_correct hwd (ht a x hx))
    fun x hx => correct_of_correct hwd (ht a x hx) (ht b x hx) (hcomp x (lt_of_isStandard hx hd'))
  obtain ⟨c, hc⟩ := exists_table_code hT E (τ (S a)) s a d'
  refine ⟨c, fun x hx z hz => ?_⟩
  rw [hE', hc x (lt_of_isStandard hx hd') z (hz.trans_lt haa), hs x hx z (hz.trans haa.le)]

end P0028
