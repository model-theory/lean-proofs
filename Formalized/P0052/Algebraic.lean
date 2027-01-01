module

public import Formalized.Common.DefinableMap
public import Formalized.Common.Monster
public import Formalized.Common.VCMinimal
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.Common.AlgebraicTuple
import Formalized.Common.EncardUnion
import Formalized.P0052.Control
import Formalized.P0052.Covers
import Formalized.P0052.UniformBalls

/-!
# P0052: finite covers and algebraic indices

The induction that proves the main theorem gives a bound for families of sets that are indexed by a
finite cover of the space of parameters. Here we state this theorem for a complete VC-minimal theory
`T` with the monster model `𝕄`, and we derive the corollary on families of sets whose indices are
algebraic over a fixed tuple and `n` elements of `𝕄`. In the paper these are Theorem 1.5 and
Corollary 1.6.

* `P0052.exists_encard_traces_le_of_isVCMinimal`: the theorem on finite covers for definable
  conditions on tuples of elements of `𝕄`. As in the paper, it assumes a bound for the number of
  different sets that belong to given values of the parameters.
* `P0052.exists_encard_traces_le_of_setoid`: the theorem on finite covers for formulas and
  imaginary elements, in the special case that boundedly many imaginary elements `e` belong to given
  values of the parameters.
* `P0052.exists_encard_traces_le_of_algebraic`: a general form of the corollary, for a definable
  family of sets.
* `P0052.exists_encard_traces_le_of_algebraic_class`: the corollary for imaginary elements, as in
  the paper.
* `P0052.exists_encard_traces_le_of_mem_acl`: the special case in which the indices are tuples of
  algebraic elements of `𝕄`.

## Imaginary elements

In the paper the indices and the elements of the sets can be imaginary elements. An imaginary
element is the class of a finite tuple with respect to an equivalence relation `s` that is definable
without parameters. Here we speak of the tuples and of `s`, and it is not even necessary that `s` is
definable. The class of the tuple `e` is *algebraic* over a set of parameters if `e` lies in a set
that is definable over these parameters and meets only finitely many classes. The fixed tuple `c`
can stand for an imaginary element, too: every imaginary element that is algebraic over the class of
`c` is algebraic over `c`.

The first theorem does not mention equivalence relations, but it already contains the second one,
and Theorem 1.5 of the paper for all imaginary elements: only the number of the different sets has
to be bounded there, and not the number of the tuples by which they are indexed. So the tuples in
the class of an imaginary element can take its place.
-/

@[expose] public section

open Set Cardinal FirstOrder

namespace P0052

universe u v w

/-! ### Families with few members -/

/-- The map `f` has at most `p` values on the set `S` if and only if among any `p + 1` elements of
`S` there are two at which it has the same value. -/
theorem encard_image_le_iff {I Z : Type*} {f : I → Z} {S : Set I} {p : ℕ} :
    (f '' S).encard ≤ p ↔
      ∀ d : Fin (p + 1) → I, (∀ l, d l ∈ S) → ∃ l l', l ≠ l' ∧ f (d l) = f (d l') := by
  constructor
  · intro h d hd
    by_contra! hcon
    have hinj : Function.Injective fun l => f (d l) :=
      fun l l' hl => by_contra fun hne => hcon l l' hne hl
    have hle := (encard_le_encard (range_subset_iff.2 fun l => mem_image_of_mem f (hd l))).trans h
    rw [← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin] at hle
    exact Nat.not_succ_le_self p (by exact_mod_cast hle)
  · intro h
    by_contra! hlt
    obtain ⟨t, ht, htp⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hfin : t.Finite := finite_of_encard_eq_coe (k := p + 1) (by exact_mod_cast htp)
    lift t to Finset Z using hfin
    have htp' : t.card = p + 1 := by exact_mod_cast (encard_coe_eq_coe_finsetCard t).symm.trans htp
    let e := (t.equivFinOfCardEq htp').symm
    choose d hd hde using fun l => ht (e l).2
    obtain ⟨l, l', hl, h'⟩ := h d hd
    exact hl (e.injective (Subtype.ext (by rw [← hde, ← hde]; exact h')))

/-- Let `Y` be a definable family of subsets of a power of `M`, and let the set `S x` of indices
depend definably on `x`. The condition that there are at most `p` sets `Y e` with `e ∈ S x` is
definable. -/
theorem definableMap_encard_image_le {L : Language.{u, v}} {M : Type w} [L.Structure M] {X : Type*}
    [L.DefinableSpace M X] {ε ω : Type} [Finite ε] [Finite ω] {Y : (ε → M) → Set (ω → M)}
    (hY : L.DefinableMap M Y) {S : X → Set (ε → M)} (hS : L.DefinableMap M S) (p : ℕ) :
    L.DefinableMap M fun x => (Y '' S x).encard ≤ p := by
  have h (x : X) : (Y '' S x).encard ≤ p ↔ ∀ d : Fin (p + 1) × ε → M,
      (∀ l, (fun j => d (l, j)) ∈ S x) →
        ∃ l l', l ≠ l' ∧ ∀ i, i ∈ Y (fun j => d (l, j)) ↔ i ∈ Y fun j => d (l', j) := by
    rw [encard_image_le_iff]
    simp only [← Set.ext_iff]
    exact ⟨fun h d => h fun l j => d (l, j), fun h d => h fun x => d x.1 x.2⟩
  simp only [h]
  fun_prop

/-! ### Parameters as variables -/

/-- A set that is definable over the entries of a tuple `p` is defined by a formula in which the
entries of `p` are substituted for some of the variables. -/
theorem exists_formula_of_definable_range {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {K α : Type*} {p : α → M} {G : Set (K → M)} (hG : (range p).Definable L G) :
    ∃ ψ : L.Formula (K ⊕ α), ∀ x, ψ.Realize (Sum.elim x p) ↔ x ∈ G := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hG
  choose f hf using fun x : range p => x.2
  refine ⟨φ.relabel (Sum.elim (fun x => .inr (f x)) .inl), fun x => ?_⟩
  rw [Language.Formula.realize_relabel, mem_ofPred_eq]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with i | i
  · exact hf i
  · rfl

/-! ### Finite covers -/

section Monster

variable {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)}
  [L.Structure 𝕄] [𝕄 ⊨ T]

/-- **Finite covers.** Let `T` be a complete VC-minimal theory with the monster model `𝕄`. Let
`E e b c` and `χ i e b c` be definable conditions on finite tuples, where `b` has `n` entries.
Suppose that for all `b` and `c` there are at most `p` different sets `{i | χ i e b c}` with
`E e b c`. Then there is a constant `C` such that for all `c` and for every finite nonempty set `J`
there are at most `C * |J| ^ n` different sets of the form `{i ∈ J | χ i e b c}` with `E e b c`,
where `b` ranges over all `n`-tuples. -/
theorem exists_encard_traces_le_of_isVCMinimal (hc : T.IsComplete) (hT : T.IsVCMinimal)
    (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ) (n : ℕ) {ε ω ζ : Type} [Finite ε]
    [Finite ω] [Finite ζ] {E : (ε → 𝕄) → (Fin n → 𝕄) → (ζ → 𝕄) → Prop}
    {χ : (ω → 𝕄) → (ε → 𝕄) → (Fin n → 𝕄) → (ζ → 𝕄) → Prop}
    (hE : L.DefinableMap 𝕄 fun x : (ε → 𝕄) × (Fin n → 𝕄) × (ζ → 𝕄) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap 𝕄 fun x : (ω → 𝕄) × (ε → 𝕄) × (Fin n → 𝕄) × (ζ → 𝕄) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2)
    {p : ℕ} (hp : ∀ b c, {Z | ∃ e, E e b c ∧ {i | χ i e b c} = Z}.encard ≤ p) :
    ∃ C : ℕ, ∀ (c : ζ → 𝕄) (J : Finset (ω → 𝕄)), J.Nonempty →
      {Z | ∃ b e, E e b c ∧ {i | i ∈ J ∧ χ i e b c} = Z}.encard ≤ (C * J.card ^ n : ℕ) := by
  rcases subsingleton_or_nontrivial 𝕄 with h | h
  · refine ⟨1, fun c J hJ => le_trans (encard_le_one_iff.2 ?_)
      (Nat.one_le_cast.2 (by rw [one_mul]; exact Nat.one_le_pow _ _ hJ.card_pos))⟩
    rintro _ _ ⟨b, e, -, rfl⟩ ⟨b', e', -, rfl⟩
    rw [Subsingleton.elim b b', Subsingleton.elim e e']
  · exact exists_encard_traces_le h𝕄 hκ hL (hasUniformBalls hc hT h𝕄.isSaturated hκ hL) n hE hχ hp

/-- **Finite covers, with imaginary elements.** Let `E(e; y, z)` and `χ(w; e, y, z)` be formulas,
where `y` consists of `n` variables. The tuples `w` and `e` stand for their classes with respect to
the equivalence relations `r` and `s`, and `χ` depends only on these classes. Suppose that for all
`b` and `c` the solutions of `E(e; b, c)` lie in at most `p` classes. Then there is a constant `C`
such that for all `c` and for every finite nonempty set `J` of classes there are at most
`C * |J| ^ n` different sets of the form `{j ∈ J | χ(j; e, b, c)}` with `E(e; b, c)`, where `b`
ranges over all `n`-tuples of elements of `𝕄`.

This is a special case of Theorem 1.5 of the paper. There, the solutions of `E(e; b, c)` may lie in
infinitely many classes, but they give at most `p` different sets `{w | χ(w; e, b, c)}`. The
preceding theorem has this weaker hypothesis. -/
theorem exists_encard_traces_le_of_setoid (hc : T.IsComplete) (hT : T.IsVCMinimal)
    (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ) {n p : ℕ} {ε ω ζ : Type} [Finite ε]
    [Finite ω] [Finite ζ] (E : L.Formula (ε ⊕ Fin n ⊕ ζ)) (χ : L.Formula (ω ⊕ ε ⊕ Fin n ⊕ ζ))
    (r : Setoid (ω → 𝕄)) (s : Setoid (ε → 𝕄))
    (hχ : ∀ i i' e e' b c, r i i' → s e e' → (χ.Realize (Sum.elim i (Sum.elim e (Sum.elim b c))) ↔
      χ.Realize (Sum.elim i' (Sum.elim e' (Sum.elim b c)))))
    (hp : ∀ b c, (Quotient.mk s '' {e | E.Realize (Sum.elim e (Sum.elim b c))}).encard ≤ p) :
    ∃ C : ℕ, ∀ (c : ζ → 𝕄) (J : Finset (Quotient r)), J.Nonempty →
      {Z | ∃ b e, E.Realize (Sum.elim e (Sum.elim b c)) ∧ {j | j ∈ J ∧ ∃ i, Quotient.mk r i = j ∧
        χ.Realize (Sum.elim i (Sum.elim e (Sum.elim b c)))} = Z}.encard ≤ (C * J.card ^ n : ℕ) := by
  obtain ⟨C, hC⟩ := exists_encard_traces_le_of_isVCMinimal hc hT h𝕄 hκ hL n
    (E := fun e b (c : ζ → 𝕄) => E.Realize (Sum.elim e (Sum.elim b c)))
    (χ := fun i e b (c : ζ → 𝕄) => χ.Realize (Sum.elim i (Sum.elim e (Sum.elim b c))))
    (by fun_prop) (by fun_prop) (p := p) fun b c => by
      -- the sets depend only on the class of `e`
      refine le_trans ?_ ((encard_image_le (fun q : Quotient s =>
        {i | χ.Realize (Sum.elim i (Sum.elim q.out (Sum.elim b c)))}) _).trans (hp b c))
      refine encard_le_encard ?_
      rintro _ ⟨e, he, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, ext fun i => hχ _ _ _ _ _ _ (r.refl i) (Quotient.mk_out e)⟩
  refine ⟨C, fun c J hJ => ?_⟩
  -- we replace the classes in `J` by representatives
  let J' : Finset (ω → 𝕄) := J.map ⟨Quotient.out, Quotient.out_injective⟩
  have h := hC c J' (hJ.map)
  rw [Finset.card_map] at h
  refine le_trans ?_ h
  rw [← (image_injective.2 (Quotient.out_injective (s := r))).encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨_, ⟨b, e, he, rfl⟩, rfl⟩
  refine ⟨b, e, he, ?_⟩
  ext i
  constructor
  · rintro ⟨hi, h⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨j, ⟨hj, _, j.out_eq, h⟩, rfl⟩
  · rintro ⟨j, ⟨hj, i, rfl, h⟩, rfl⟩
    exact ⟨Finset.mem_map.2 ⟨_, hj, rfl⟩, (hχ _ _ _ _ _ _ (Quotient.mk_out i) (s.refl e)).2 h⟩

/-! ### Algebraic indices -/

/-- **Algebraic indices, the general form.** Let `Y` be a definable family of subsets of a power of
`𝕄`, let `X` be a definable set of indices, and let `c` be a finite tuple. Suppose that for every
`e ∈ X` there are an `n`-tuple `b` and a set `G` that is definable over `b` and `c` and contains `e`
such that there are only finitely many different sets `Y e'` with `e' ∈ X ∩ G`. Then there is a
constant `C` such that every finite nonempty set `A` has at most `C * |A| ^ n` different subsets of
the form `A ∩ Y e` with `e ∈ X`.

By compactness, finitely many formulas are enough to define the sets `G` for all `e ∈ X`, and there
is a common bound for the numbers of the sets `Y e'`. We apply the theorem on finite covers to each
of these formulas. -/
theorem exists_encard_traces_le_of_algebraic (hc : T.IsComplete) (hT : T.IsVCMinimal)
    (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ) {n : ℕ} {ε ω ζ : Type} [Finite ε]
    [Finite ω] [Finite ζ] {Y : (ε → 𝕄) → Set (ω → 𝕄)} (hY : L.DefinableMap 𝕄 Y)
    {X : Set (ε → 𝕄)} (hX : L.IsDefinableSet 𝕄 X) (c : ζ → 𝕄)
    (halg : ∀ e ∈ X, ∃ (b : Fin n → 𝕄) (G : Set (ε → 𝕄)), (range b ∪ range c).Definable L G ∧
      e ∈ G ∧ (Y '' (X ∩ G)).Finite) :
    ∃ C : ℕ, ∀ A : Finset (ω → 𝕄), A.Nonempty →
      {S | ∃ e ∈ X, {a | a ∈ A ∧ a ∈ Y e} = S}.encard ≤ (C * A.card ^ n : ℕ) := by
  have hX' : L.DefinableMap 𝕄 fun e => e ∈ X := hX
  -- `E (ψ, p) e b c` says that `e ∈ X` satisfies `ψ(e; b, c)`, and that at most `p` sets `Y e'`
  -- belong to the elements `e'` of `X` with this property
  let S (ψ : L.Formula (ε ⊕ Fin n ⊕ ζ)) (b : Fin n → 𝕄) (c : ζ → 𝕄) : Set (ε → 𝕄) :=
    {e | e ∈ X ∧ ψ.Realize (Sum.elim e (Sum.elim b c))}
  let E (k : L.Formula (ε ⊕ Fin n ⊕ ζ) × ℕ) (e : ε → 𝕄) (b : Fin n → 𝕄) (c : ζ → 𝕄) : Prop :=
    e ∈ S k.1 b c ∧ (Y '' S k.1 b c).encard ≤ k.2
  have hE (k) : L.DefinableMap 𝕄 fun x : (ε → 𝕄) × (Fin n → 𝕄) × (ζ → 𝕄) =>
      E k x.1 x.2.1 x.2.2 :=
    .and (by fun_prop) (definableMap_encard_image_le hY
      (S := fun x : (ε → 𝕄) × (Fin n → 𝕄) × (ζ → 𝕄) => S k.1 x.2.1 x.2.2) (by fun_prop) k.2)
  -- finitely many pairs `(ψ, p)` are enough for all elements of `X`
  obtain ⟨s, hs⟩ := h𝕄.isSaturated.exists_finset_forall_exists hκ.le
    ((mk_le_of_injective Finset.singleton_injective).trans_lt
      (mk_finset_formula_lt hκ hL (ε ⊕ Fin n ⊕ ζ)))
    (P := fun k e => e ∈ X → ∃ b, E k e b c) (fun k => by have := hE k; fun_prop) fun e => by
      by_cases he : e ∈ X
      · obtain ⟨b, G, hG, heG, hfin⟩ := halg e he
        obtain ⟨ψ, hψ⟩ := exists_formula_of_definable_range (Sum.elim_range b c ▸ hG)
        have hSG : S ψ b c = X ∩ G := ext fun x => and_congr_right fun _ => hψ x
        exact ⟨(ψ, (Y '' (X ∩ G)).ncard), fun _ =>
          ⟨b, ⟨he, (hψ e).2 heG⟩, by rw [hSG]; exact hfin.cast_ncard_eq.ge⟩⟩
      · exact ⟨(⊥, 0), fun h => (he h).elim⟩
  choose C hC using fun k => exists_encard_traces_le_of_isVCMinimal hc hT h𝕄 hκ hL n
    (E := E k) (χ := fun i e _ _ => i ∈ Y e) (hE k) (by fun_prop) (p := k.2) fun b c => by
      by_cases h : (Y '' S k.1 b c).encard ≤ k.2
      · refine (encard_le_encard ?_).trans h
        rintro _ ⟨e, he, rfl⟩
        exact ⟨e, he.1, rfl⟩
      · rw [show {Z | ∃ e, E k e b c ∧ {i | i ∈ Y e} = Z} = ∅ from
          eq_empty_of_forall_notMem fun Z ⟨e, he, _⟩ => h he.2, encard_empty]
        exact zero_le
  refine ⟨s.card * ∑ k ∈ s, C k, fun A hA => ?_⟩
  have hsub : {S | ∃ e ∈ X, {a | a ∈ A ∧ a ∈ Y e} = S} ⊆ ⋃ k ∈ (s : Set _),
      {Z | ∃ b e, E k e b c ∧ {i | i ∈ A ∧ i ∈ Y e} = Z} := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨k, hk, h⟩ := hs e
    obtain ⟨b, hb⟩ := h he
    exact mem_iUnion₂.2 ⟨k, hk, b, e, hb, rfl⟩
  refine (encard_le_encard hsub).trans ((encard_biUnion_le_mul
    (b := ((∑ k ∈ s, C k) * A.card ^ n : ℕ)) (encard_coe_eq_coe_finsetCard s).le
      fun k hk => (hC k c A hA).trans ?_).trans (le_of_eq ?_))
  · exact Nat.cast_le.2 (Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) hk))
  · push_cast
    ring

/-- **Algebraic indices, with imaginary elements.** This is Corollary 1.6 of the paper. Let
`φ(x; e)` be a formula, let `X` be a definable set of tuples `e`, and let `s` be an equivalence
relation such that `φ(x; e)` and `φ(x; e')` define the same set if `e` and `e'` are equivalent
elements of `X`. Suppose that the class of every `e ∈ X` is algebraic over the tuple `c` and some
`n`-tuple `b` of elements of `𝕄`: there is a set `G` that is definable over `b` and `c`, contains
`e` and meets only finitely many classes. Then there is a constant `C` such that for every finite
nonempty set `A` there are at most `C * |A| ^ n` different sets `{a ∈ A | φ(a; e)}` with
`e ∈ X`. -/
theorem exists_encard_traces_le_of_algebraic_class (hc : T.IsComplete) (hT : T.IsVCMinimal)
    (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ) {n : ℕ} {ε ω ζ : Type} [Finite ε]
    [Finite ω] [Finite ζ] (φ : L.Formula (ω ⊕ ε)) {X : Set (ε → 𝕄)}
    (hX : (univ : Set 𝕄).Definable L X) (s : Setoid (ε → 𝕄))
    (hφ : ∀ e ∈ X, ∀ e' ∈ X, s e e' →
      ∀ a, φ.Realize (Sum.elim a e) ↔ φ.Realize (Sum.elim a e')) (c : ζ → 𝕄)
    (halg : ∀ e ∈ X, ∃ (b : Fin n → 𝕄) (G : Set (ε → 𝕄)), (range b ∪ range c).Definable L G ∧
      e ∈ G ∧ (Quotient.mk s '' G).Finite) :
    ∃ C : ℕ, ∀ A : Finset (ω → 𝕄), A.Nonempty →
      {S | ∃ e ∈ X, {a | a ∈ A ∧ φ.Realize (Sum.elim a e)} = S}.encard ≤
        (C * A.card ^ n : ℕ) := by
  refine exists_encard_traces_le_of_algebraic hc hT h𝕄 hκ hL
    (Y := fun e => {a | φ.Realize (Sum.elim a e)}) (by fun_prop)
    (Language.isDefinableSet_iff_definable.2 hX) c fun e he => ?_
  obtain ⟨b, G, hG, heG, hfin⟩ := halg e he
  refine ⟨b, G, hG, heG, ?_⟩
  -- the sets depend only on the classes of the elements of `X`
  have : Nonempty (ε → 𝕄) := ⟨e⟩
  refine ((hfin.subset (image_mono (inter_subset_right (s := X)))).image fun q =>
    {a | φ.Realize (Sum.elim a (Function.invFunOn (Quotient.mk s) (X ∩ G) q))}).subset ?_
  rintro _ ⟨e', he', rfl⟩
  have h := mem_image_of_mem (Quotient.mk s) he'
  exact ⟨_, h, ext fun a => hφ _ (Function.invFunOn_mem h).1 _ he'.1
    (Quotient.exact (Function.invFunOn_eq h)) a⟩

/-- **Algebraic indices in `𝕄`.** Let `φ(x; e)` be a formula, and let `X` be a definable set of
tuples `e`. Suppose that for every `e ∈ X` there is an `n`-tuple `b` of elements of `𝕄` such that
all entries of `e` are algebraic over `b` and the fixed tuple `c`. Then there is a constant `C` such
that for every finite nonempty set `A` there are at most `C * |A| ^ n` different sets
`{a ∈ A | φ(a; e)}` with `e ∈ X`. -/
theorem exists_encard_traces_le_of_mem_acl (hc : T.IsComplete) (hT : T.IsVCMinimal)
    (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ) {n : ℕ} {ε ω ζ : Type} [Finite ε]
    [Finite ω] [Finite ζ] (φ : L.Formula (ω ⊕ ε)) {X : Set (ε → 𝕄)}
    (hX : (univ : Set 𝕄).Definable L X) (c : ζ → 𝕄)
    (halg : ∀ e ∈ X, ∃ b : Fin n → 𝕄, ∀ j, e j ∈ L.acl 𝕄 (range b ∪ range c)) :
    ∃ C : ℕ, ∀ A : Finset (ω → 𝕄), A.Nonempty →
      {S | ∃ e ∈ X, {a | a ∈ A ∧ φ.Realize (Sum.elim a e)} = S}.encard ≤
        (C * A.card ^ n : ℕ) := by
  refine exists_encard_traces_le_of_algebraic_class hc hT h𝕄 hκ hL φ hX ⊥
    (fun e _ e' _ h a => by rw [show e = e' from h]) c fun e he => ?_
  obtain ⟨b, hb⟩ := halg e he
  obtain ⟨G, hG, hfin, heG⟩ := Language.exists_finite_definable_of_mem_acl hb
  exact ⟨b, G, hG, heG, hfin.image _⟩

end Monster

end P0052
