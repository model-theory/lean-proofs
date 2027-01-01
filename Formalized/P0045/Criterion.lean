module

public import Formalized.Common.FinitelySatisfiableTypes

/-!
# P0045: a criterion for types that are not compatible

Let `U` be a saturated structure, for example a monster model, and let `M` be a small elementary
substructure of `U`. Let `ρ(y, x)` and `λ(x, e)` be formulas. We think of `y` as a point in an
ultrametric space, of `x` and `e` as heights, and we read `ρ(y, x)` as "the ball of height `x`
around `y` is red" and `λ(x, e)` as "the height `x` lies below the height `e`". Nothing of this is
assumed. We say that two points `y` and `z` are *near* for `e` if the balls around `y` and `z` have
the same colour at all heights below `e`, that is, if `ρ(y, x) ↔ ρ(z, x)` holds for all `x` with
`λ(x, e)` (`P0045.Near`).

The criterion `P0045.isCounterexample_of_near` says the following. Let `z` be a point that can be
approximated by points of `M`: there is a family of points `y i` and heights `u i` in `M` such that
`y i` and `z` are near for `u i`, and such that every `c ∈ M` lies below almost all `u i`, in the
strong sense that everything below `c` is below `u i`, too. Let `p` and `q` be global types that
are finitely satisfiable in `M` and have the same Morley sequences over `M`. Suppose that the ball
around `z` is red according to `p` and not red according to `q`. Then `p` and `q` are not compatible
over `M`, and they have all properties that are listed in `P0045.IsCounterexample`.

This is Proposition 2.5 of the paper in another form. The paper assumes that the heights are
linearly ordered, and that the distance of two points is a height.

## The proof

Let `(y, e)` be a limit of the pairs `(y i, u i)`, in a saturated structure. Then the type of
`(y, e)` over `M` and `z` is finitely satisfiable in `M`, and so it does not fork over `M`. The
points `y` and `z` are near for `e`, and every element of `M` lies below `e`. According to `p`, the
element `x` lies below `e`, and so the balls of height `x` around `y` and around `z` have the same
colour. But according to `p` the first ball is red, and according to `q` the second one is not.

Now let `(y', e')` be any pair with the same type as `(y, e)` over `M`. Then `x` satisfies the
formula `ρ(y', x) ∧ ¬ ρ(z, x) ∧ λ(x, e')`. This formula divides over `M`
(`P0045.exists_divides_of_near`). Indeed, `y'` and `z` are near for all elements of `M`. Hence in a
Morley sequence of triples `(y', z, e')`, for a type that is finitely satisfiable in `M`, the points
of an earlier triple are near for the height of a later triple, and so no `x` satisfies the formulas
of both triples.
-/

@[expose] public section

universe u v w u₁

open Cardinal FirstOrder FirstOrder.Language

namespace P0045

/-- The global types `p` and `q` **have the same Morley sequences** over the set `A`: both have
Morley sequences over `A`, and all Morley sequences of `p` and of `q` over `A` have the same type
over `A`. This is the condition `p^(ω)|_A = q^(ω)|_A`. -/
def SameMorleySequences {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} (A : Set U)
    (p q : L.GlobalType U α) : Prop :=
  (∃ a, p.IsMorleySequence A a) ∧ (∃ b, q.IsMorleySequence A b) ∧
    ∀ a b, p.IsMorleySequence A a → q.IsMorleySequence A b →
      L.SameTypeOver A (Function.uncurry a) (Function.uncurry b)

/-- The global types `p` and `q` in a single variable are a **counterexample** over the elementary
substructure `M` of `U`: they have the properties (i), (ii) and (iii) of Theorem 1.3 of the paper.
So they have the same Morley sequences over `M`, but they are not compatible over `M`. -/
structure IsCounterexample {L : Language.{0, 0}} {U : Type} [L.Structure U]
    (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)) : Prop where
  /-- (i) Both types are finitely satisfiable in `M`. -/
  isFinitelySatisfiableIn : p.IsFinitelySatisfiableIn (M : Set U) ∧
    q.IsFinitelySatisfiableIn (M : Set U)
  /-- (i) Hence both types are invariant over `M`. -/
  isInvariant : p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U)
  /-- (ii) Both types have the same Morley sequences over `M`. -/
  sameMorleySequences : SameMorleySequences (M : Set U) p q
  /-- (iii) There are countable sets `B` and `C` that contain `M` such that `B` is independent from
  `C` over `M`, and such that the following holds. The restrictions of `p` to `B` and of `q` to `C`
  have no common realization. For every set `B'` with the same type as `B` over `M`, given by its
  enumeration `f` along `B`, if `a` realizes the restrictions of `p` to `B'` and of `q` to `C`, then
  the type of `a` over `B' ∪ C` forks over `M`. -/
  exists_sets : ∃ B C : Set U, (M : Set U) ⊆ B ∧ (M : Set U) ⊆ C ∧ B.Countable ∧ C.Countable ∧
    ¬ L.TypeForks (fun b : B => (b : U)) C (M : Set U) ∧
    (¬ ∃ a, p.Realizes B a ∧ q.Realizes C a) ∧
    ∀ f : B → U, L.SameTypeOver (M : Set U) (fun b : B => (b : U)) f →
      ∀ a, p.Realizes (Set.range f) a → q.Realizes C a →
        L.TypeForks a (Set.range f ∪ C) (M : Set U)

/-- The two types of a counterexample are not compatible over `M`, for every uncountable `κ`. -/
theorem IsCounterexample.not_compatible {L : Language.{0, 0}} {U : Type} [L.Structure U]
    {M : L.ElementarySubstructure U} {p q : L.GlobalType U (Fin 1)} (h : IsCounterexample M p q)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) : ¬ p.Compatible κ (M : Set U) q := fun h' => by
  obtain ⟨B, C, hMB, hMC, hB, hC, hBC, hno, -⟩ := h.exists_sets
  obtain ⟨a, ha, ha', -⟩ := h' B C hMB hMC (hB.le_aleph0.trans_lt hκ) (hC.le_aleph0.trans_lt hκ) _
    (.refl _ _) hBC
  rw [Subtype.range_coe] at ha
  exact hno ⟨a, ha, ha'⟩

/-! ### Near points -/

section Near

variable {L : Language.{0, 0}} {U : Type*} [L.Structure U] (ρ lt : L.Formula (Fin 2))

/-- The elements `y` and `z` are **near** for `e`: for all `x` such that `lt(x, e)` holds, `ρ(y, x)`
holds if and only if `ρ(z, x)` holds. -/
def Near (e y z : U) : Prop :=
  ∀ x, lt.Realize ![x, e] → (ρ.Realize ![y, x] ↔ ρ.Realize ![z, x])

/-- A formula for the relation `P0045.Near`. -/
noncomputable def nearFormula : L.Formula (Fin 3) :=
  Formula.iAlls Unit ((lt.relabel ![.inr (), .inl 0]).imp
    ((ρ.relabel ![.inl 1, .inr ()]).iff (ρ.relabel ![.inl 2, .inr ()])))

/-- The element `c` lies **below** `e`: we have `lt(c, e)`, and `lt(x, c)` implies `lt(x, e)` for
all `x`. -/
def Below (c e : U) : Prop :=
  lt.Realize ![c, e] ∧ ∀ x, lt.Realize ![x, c] → lt.Realize ![x, e]

/-- A formula for the relation `P0045.Below`. -/
noncomputable def belowAllFormula : L.Formula (Fin 2) :=
  lt ⊓ Formula.iAlls Unit ((lt.relabel ![.inr (), .inl 0]).imp (lt.relabel ![.inr (), .inl 1]))

variable {ρ lt}

theorem realize_relabel_cons {γ : Type*} (φ : L.Formula (Fin 2)) (i j : γ) (v : γ → U) :
    (φ.relabel ![i, j]).Realize v ↔ φ.Realize ![v i, v j] := by
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

theorem realize_nearFormula {v : Fin 3 → U} :
    (nearFormula ρ lt).Realize v ↔ Near ρ lt (v 0) (v 1) (v 2) := by
  simp only [nearFormula, Near, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
    realize_relabel_cons, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h x => h fun _ => x, fun h x => h (x ())⟩

theorem realize_belowAllFormula {v : Fin 2 → U} :
    (belowAllFormula lt).Realize v ↔ Below lt (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  simp only [belowAllFormula, Below, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, realize_relabel_cons, Sum.elim_inl, Sum.elim_inr]
  rw [← hv]
  exact and_congr_right fun _ => ⟨fun h x => h fun _ => x, fun h x => h (x ())⟩

theorem Near.symm {e y z : U} (h : Near ρ lt e y z) : Near ρ lt e z y := fun x hx => (h x hx).symm

theorem Near.trans {e y z w : U} (h : Near ρ lt e y z) (h' : Near ρ lt e z w) : Near ρ lt e y w :=
  fun x hx => (h x hx).trans (h' x hx)

/-- Points that are near for `e` are near for every element that lies below `e`. -/
theorem Near.mono {c e y z : U} (h : Near ρ lt e y z) (hc : Below lt c e) : Near ρ lt c y z :=
  fun x hx => h x (hc.2 x hx)

end Near

variable {L : Language.{0, 0}} {U : Type} [L.Structure U] {ρ lt : L.Formula (Fin 2)}

/-! ### Limits and formulas -/

/-- Let `d` realize the restriction to `B` of the limit of the tuples `c i`. Then `d` satisfies a
formula with parameters `b` from `B` if and only if almost all `c i` satisfy it. The map `x` says
which variables of the formula stand for entries of `d` and which ones for parameters. -/
theorem realize_iff_eventually {α β γ ι : Type*} {𝒰 : Ultrafilter ι} {c : ι → α → U} {B : Set U}
    {d : α → U} (hd : (GlobalType.limit (L := L) 𝒰 c).Realizes B d) (φ : L.Formula γ)
    (x : γ → α ⊕ β) {b : β → U} (hb : ∀ i, b i ∈ B) :
    φ.Realize (Sum.elim d b ∘ x) ↔ ∀ᶠ i in (𝒰 : Filter ι), φ.Realize (Sum.elim (c i) b ∘ x) := by
  simpa only [GlobalType.contains_limit, Formula.realize_relabel] using
    (hd.realize_iff (φ.relabel x) b hb).symm

/-- Tuples with the same type over `C` satisfy the same formulas with parameters `b` from `C`. -/
theorem realize_iff_of_sameTypeOver {α β γ : Type*} {C : Set U} {a a' : α → U}
    (h : L.SameTypeOver C a a') (φ : L.Formula γ) (x : γ → α ⊕ β) {b : β → U}
    (hb : ∀ i, b i ∈ C) : φ.Realize (Sum.elim a b ∘ x) ↔ φ.Realize (Sum.elim a' b ∘ x) := by
  simpa only [Formula.realize_relabel] using h.realize_iff (φ.relabel x) b hb

/-- **A formula that divides.** Let `U` be `κ`-saturated, where `κ` is uncountable, and let `M` be a
small elementary substructure of `U`. Let `y` and `z` be near for all elements of `M`. Then the
formula `ρ(y, x) ∧ ¬ ρ(z, x) ∧ lt(x, e)` divides over `M`, for every `e`. -/
theorem exists_divides_of_near {κ : Cardinal.{0}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ)
    (M : L.ElementarySubstructure U) (hM : #(M : Set U) < κ) {y z : U} (e : U)
    (h : ∀ c ∈ M, Near ρ lt c y z) :
    ∃ φ : L.Formula (Fin 1 ⊕ Fin 3), φ.Divides ![y, z, e] (M : Set U) ∧
      ∀ (a : Fin 1 → U) (b : Fin 3 → U), φ.Realize (Sum.elim a b) ↔
        ρ.Realize ![b 0, a 0] ∧ ¬ ρ.Realize ![b 1, a 0] ∧ lt.Realize ![a 0, b 2] := by
  let φ : L.Formula (Fin 1 ⊕ Fin 3) := ρ.relabel ![.inr 0, .inl 0] ⊓
    ((ρ.relabel ![.inr 1, .inl 0]).not ⊓ lt.relabel ![.inl 0, .inr 2])
  have hφ (a : Fin 1 → U) (b : Fin 3 → U) : φ.Realize (Sum.elim a b) ↔
      ρ.Realize ![b 0, a 0] ∧ ¬ ρ.Realize ![b 1, a 0] ∧ lt.Realize ![a 0, b 2] := by
    simp only [φ, Formula.realize_inf, Formula.realize_not, realize_relabel_cons, Sum.elim_inl,
      Sum.elim_inr]
  refine ⟨φ, ?_, hφ⟩
  -- a Morley sequence of a coheir of the type of the triple over `M`
  obtain ⟨ι, 𝒰, c, hc, hbc⟩ := GlobalType.exists_limit_realizes M ![y, z, e]
  obtain ⟨s, hs⟩ := GlobalType.exists_isMorleySequence hU hκ hM (GlobalType.limit 𝒰 c)
  have hsb (i : ℕ) : L.SameTypeOver (M : Set U) (s i) ![y, z, e] := fun ψ =>
    (((hs i).mono Set.subset_union_left).realize_iff ψ _ fun x => x.2).symm.trans
      (hbc.realize_iff ψ _ fun x => x.2)
  have hid : (ElementaryEmbedding.refl L U : U → U) = id := funext ElementaryEmbedding.refl_apply
  refine ⟨U, inferInstance, .refl L U, 2, s, fun i => ?_, fun J hJ => ?_⟩
  · rw [hid, Set.image_id]
    exact hsb i
  -- the points of an earlier triple are near for the height of a later triple
  have key {i j : ℕ} (hij : j < i) : Near ρ lt (s i 2) (s j 0) (s j 1) := by
    have h₁ := realize_iff_eventually (hs i) (nearFormula ρ lt) ![.inl 2, .inr 0, .inr 1]
      (b := ![s j 0, s j 1]) (Fin.forall_fin_two.2
        ⟨.inr ⟨j, hij, 0, rfl⟩, .inr ⟨j, hij, 1, rfl⟩⟩)
    refine realize_nearFormula.1 (h₁.2 (.of_forall fun F => realize_nearFormula.2 ?_))
    have h₂ := realize_iff_of_sameTypeOver (hsb j) (nearFormula ρ lt) ![.inr 0, .inl 0, .inl 1]
      (b := ![c F 2]) (fun _ => by simpa using hc F 2)
    have h₃ := realize_nearFormula.1 (h₂.2 (realize_nearFormula.2 (h _ (hc F 2))))
    exact h₃
  rintro ⟨a, ha⟩
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hJ
  have hi := (hφ _ _).1 (ha i (by simp))
  have hj := (hφ _ _).1 (ha j (by simp))
  rcases hij.lt_or_gt with h | h
  · exact hi.2.1 ((key h _ hj.2.2).1 hi.1)
  · exact hj.2.1 ((key h _ hi.2.2).1 hj.1)

/-! ### The criterion -/

/-- Let `p` be a global type that is finitely satisfiable in `M` and contains `ρ(z, x)`. Let `y` and
`e` be elements of `B` such that `lt(c, e)` and `ρ(y, c) ↔ ρ(z, c)` hold for all `c ∈ M`. Then every
realization `a` of the restriction of `p` to `B` satisfies `ρ(y, a)` and `lt(a, e)`. -/
theorem realize_of_realizes {M B : Set U} {p : L.GlobalType U (Fin 1)}
    (hp : p.IsFinitelySatisfiableIn M) {y z e : U}
    (hz : p.Contains (ρ.relabel ![.inr (), .inl 0]) fun _ : Unit => z)
    (he : ∀ c ∈ M, lt.Realize ![c, e])
    (hy : ∀ c ∈ M, (ρ.Realize ![y, c] ↔ ρ.Realize ![z, c])) (hyB : y ∈ B) (heB : e ∈ B)
    {a : Fin 1 → U} (ha : p.Realizes B a) : ρ.Realize ![y, a 0] ∧ lt.Realize ![a 0, e] := by
  classical
  constructor
  · by_contra h
    have h₁ : ¬ p.Contains (ρ.relabel ![.inr (), .inl 0]) fun _ : Unit => y := fun h' =>
      h (realize_relabel_cons _ _ _ _ |>.1 ((ha.realize_iff _ _ fun _ => hyB).1 h'))
    obtain ⟨c, hc, h⟩ := hp {(ρ.relabel ![.inr (), .inl 0]).relabel (Sum.map id fun _ : Unit => z),
        (ρ.relabel ![.inr (), .inl 0]).not.relabel (Sum.map id fun _ : Unit => y)} (by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hz, GlobalType.contains_not.2 h₁⟩)
    have h₂ := (GlobalType.contains_iff_realize c).1 (h _ (Finset.mem_insert_self _ _))
    have h₃ := (GlobalType.contains_iff_realize c).1
      (h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [realize_relabel_cons] at h₂
    rw [Formula.realize_not, realize_relabel_cons] at h₃
    exact h₃ ((hy _ (hc 0)).2 h₂)
  · by_contra h
    have h₁ : ¬ p.Contains (lt.relabel ![.inl 0, .inr ()]) fun _ : Unit => e := fun h' =>
      h (realize_relabel_cons _ _ _ _ |>.1 ((ha.realize_iff _ _ fun _ => heB).1 h'))
    obtain ⟨c, hc, h₂⟩ := hp.exists_realize (GlobalType.contains_not.2 h₁)
    rw [Formula.realize_not, realize_relabel_cons] at h₂
    exact h₂ (he _ (hc 0))

/-- **The criterion.** Let `U` be `κ`-saturated, where `κ` is uncountable, and let `M` be a
countable elementary substructure of `U`. Let `p` and `q` be global types in one variable that are
finitely satisfiable in `M` and have the same Morley sequences over `M`. Let `z` be an element of
`U` such that `ρ(z, x)` belongs to `p` and not to `q`. Suppose that there are families of elements
`y i` and `u i` of `M`, and a proper filter `l` on the set of the indices `i`, with the following
properties: the elements `y i` and `z` are near for `u i`, and every `c ∈ M` lies below `u i` for
almost all `i` with respect to `l`. Then `p` and `q` are a counterexample over `M`. -/
theorem isCounterexample_of_near {κ : Cardinal.{0}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ)
    (M : L.ElementarySubstructure U) [Countable M] {p q : L.GlobalType U (Fin 1)}
    (hp : p.IsFinitelySatisfiableIn (M : Set U)) (hq : q.IsFinitelySatisfiableIn (M : Set U))
    (hpq : ∀ a b, p.IsMorleySequence (M : Set U) a → q.IsMorleySequence (M : Set U) b →
      L.SameTypeOver (M : Set U) (Function.uncurry a) (Function.uncurry b)) {z : U}
    (hpz : p.Contains (ρ.relabel ![.inr (), .inl 0]) fun _ : Unit => z)
    (hqz : ¬ q.Contains (ρ.relabel ![.inr (), .inl 0]) fun _ : Unit => z)
    {ι : Type*} {l : Filter ι} [l.NeBot] {y u : ι → U} (hy : ∀ i, y i ∈ M) (hu : ∀ i, u i ∈ M)
    (h₁ : ∀ i, Near ρ lt (u i) (y i) z)
    (h₂ : ∀ c ∈ M, ∀ᶠ i in l, Below lt c (u i)) : IsCounterexample M p q := by
  have hMc : (M : Set U).Countable := Set.to_countable _
  have hMκ : #(M : Set U) < κ := hMc.le_aleph0.trans_lt hκ
  have hCκ : #(insert z (M : Set U) : Set U) < κ := (hMc.insert z).le_aleph0.trans_lt hκ
  refine ⟨⟨hp, hq⟩, ⟨hp.isInvariant, hq.isInvariant⟩,
    ⟨GlobalType.exists_isMorleySequence hU hκ hMκ p,
      GlobalType.exists_isMorleySequence hU hκ hMκ q, hpq⟩, ?_⟩
  -- a limit `(d 0, d 1)` of the pairs `(y i, u i)`
  let 𝒰 : Ultrafilter ι := .of l
  obtain ⟨d, hd⟩ := GlobalType.exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hCκ
    (GlobalType.limit (L := L) 𝒰 fun i => ![y i, u i])
  have hcM (i : ι) (k : Fin 2) : ![y i, u i] k ∈ (M : Set U) := by
    revert k
    exact Fin.forall_fin_two.2 ⟨hy i, hu i⟩
  -- the points `d 0` and `z` are near for `d 1`, and every element of `M` lies below `d 1`
  have hdz : Near ρ lt (d 1) (d 0) z := by
    have h := realize_iff_eventually hd (nearFormula ρ lt) ![.inl 1, .inl 0, .inr ()]
      (b := fun _ : Unit => z) fun _ => Set.mem_insert _ _
    exact realize_nearFormula.1 (h.2 (.of_forall fun i => realize_nearFormula.2 (h₁ i)))
  have hdM (c : U) (hc : c ∈ M) : lt.Realize ![c, d 1] := by
    have h := realize_iff_eventually hd (lt.relabel ![Sum.inr (), .inl (1 : Fin 2)]) id
      (b := fun _ : Unit => c) fun _ => Set.mem_insert_of_mem _ hc
    simp only [realize_relabel_cons] at h
    exact h.2 (((h₂ c hc).filter_mono (Ultrafilter.of_le l)).mono fun i hi => hi.1)
  -- for every `c ∈ M` there is a point in `M` that is near to `d 0` and to `z` for `c`
  have hdb (c : U) (hc : c ∈ M) : ∃ b ∈ M, Near ρ lt c (d 0) b ∧ Near ρ lt c b z := by
    obtain ⟨i, hi⟩ := (h₂ c hc).exists
    refine ⟨y i, hy i, ?_, (h₁ i).mono hi⟩
    have h := realize_iff_eventually hd (nearFormula ρ lt) ![.inr 0, .inl 0, .inr 1]
      (b := ![c, y i]) (Fin.forall_fin_two.2
        ⟨Set.mem_insert_of_mem _ hc, Set.mem_insert_of_mem _ (hy i)⟩)
    refine realize_nearFormula.1 (h.2 (((h₂ _ (hu i)).filter_mono (Ultrafilter.of_le l)).mono
      fun j hj => realize_nearFormula.2 ?_))
    exact (((h₁ j).mono hj).trans (h₁ i).symm).mono hi
  have hqz' {a : Fin 1 → U} (ha : q.Realizes (insert z (M : Set U)) a) :
      ¬ ρ.Realize ![z, a 0] := fun h =>
    hqz ((ha.realize_iff _ _ fun _ => Set.mem_insert _ _).2 ((realize_relabel_cons _ _ _ _).2 h))
  refine ⟨(M : Set U) ∪ Set.range d, insert z (M : Set U), Set.subset_union_left,
    Set.subset_insert _ _, hMc.union (Set.countable_range d), hMc.insert z,
    GlobalType.not_typeForks_of_realizes_limit hcM (Set.subset_insert _ _) hd, ?_,
    fun f hf a haB haC => ?_⟩
  · rintro ⟨a, haB, haC⟩
    obtain ⟨h, h'⟩ := realize_of_realizes hp hpz hdM (fun c hc => hdz c (hdM c hc))
      (B := (M : Set U) ∪ Set.range d) (.inr ⟨0, rfl⟩) (.inr ⟨1, rfl⟩) haB
    exact hqz' haC ((hdz _ h').1 h)
  -- a pair `(f (g 0), f (g 1))` with the same type as `(d 0, d 1)` over `M`
  let g : Fin 2 → ((M : Set U) ∪ Set.range d : Set U) := fun k => ⟨d k, .inr ⟨k, rfl⟩⟩
  have hdf : L.SameTypeOver (M : Set U) d (f ∘ g) := fun ψ => by
    have h := hf (ψ.relabel (Sum.map g id))
    rwa [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
      Sum.elim_comp_map] at h
  have hfM (c : U) (hc : c ∈ M) : lt.Realize ![c, f (g 1)] := by
    have h := realize_iff_of_sameTypeOver hdf (lt.relabel ![Sum.inr (), .inl (1 : Fin 2)]) id
      (b := fun _ : Unit => c) fun _ => hc
    simp only [realize_relabel_cons] at h
    exact h.1 (hdM c hc)
  have hfz (c : U) (hc : c ∈ M) : Near ρ lt c (f (g 0)) z := by
    obtain ⟨b, hb, hb₁, hb₂⟩ := hdb c hc
    have h := realize_iff_of_sameTypeOver hdf (nearFormula ρ lt) ![.inr 0, .inl 0, .inr 1]
      (b := ![c, b]) (Fin.forall_fin_two.2 ⟨hc, hb⟩)
    have h' := realize_nearFormula.1 (h.1 (realize_nearFormula.2 hb₁))
    exact Near.trans h' hb₂
  obtain ⟨h, h'⟩ := realize_of_realizes hp hpz hfM (fun c hc => by
    obtain ⟨i, hi⟩ := (h₂ c hc).exists
    exact hfz _ (hu i) c hi.1) (Set.mem_range_self _) (Set.mem_range_self _) haB
  obtain ⟨φ, hφ, hφ'⟩ := exists_divides_of_near hU hκ M hMκ (f (g 1)) hfz
  refine ⟨3, φ, ![f (g 0), z, f (g 1)], ?_, (hφ' _ _).2 ⟨h, hqz' haC, h'⟩, hφ.forks⟩
  exact Fin.forall_fin_succ.2 ⟨.inl (Set.mem_range_self _), Fin.forall_fin_two.2
    ⟨.inr (Set.mem_insert _ _), .inl (Set.mem_range_self _)⟩⟩

end P0045
