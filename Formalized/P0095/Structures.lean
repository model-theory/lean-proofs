module

public import Formalized.Common.DefinableMap
public import Formalized.P0095.DefTools
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.P0095

/-!
# P0095: minimal fields with additional structure

The main theorem in `Formalized.P0095` is about fields without additional structure. Here a field
`K` is a structure for an arbitrary language `L`, and the field operations are definable in this
structure with parameters (`P0095.DefinesRing`). We prove Podewski's conjecture for such fields: if
`K` is infinite and every subset of `K` that is definable in the structure with parameters is finite
or cofinite, then `K` is algebraically closed (`P0095.isAlgClosed_of_isMinimal_of_definesRing`).

This follows from the theorem for fields without additional structure. If the symbols of a language
`L'` are definable in `L`, then every set that is definable in `L'` is definable in `L`
(`P0095.definable_of_definable`). So a minimal field with additional structure is also minimal as a
field.

The file also contains the tools for the other results on fields and rings with additional
structure, in `Formalized.P0095.Rings`, `Formalized.P0095.Arithmetic` and `Formalized.P0095.Orders`.

* Functions that are built from the ring operations are definable. The tactic `fun_prop` proves
  this, with the calculus of `Formalized.Common.DefinableMap`.
* In a minimal ring, the quantifier "for all but finitely many" preserves definability
  (`P0095.definableMap_eventually`).
* Uniformly definable families of sets (`P0095.IsUniformlyDefinable`). If the family of all finite
  subsets of a structure is uniformly definable, then first-order formulas may contain quantifiers
  over finite sets (`P0095.definableMap_exists_finite`). In this way one can define the set of all
  iterates of an element under a definable function (`P0095.definableMap_exists_iterate`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter Set

universe u v u' v' w

namespace P0095

/-! ### Rings with additional structure -/

/-- Let `R` be a field or a ring that is also a structure for a language `L`. The condition
`DefinesRing L R` says that the addition and the multiplication of `R` are definable in this
structure with parameters from `R`. An operation is definable if its graph is a definable set of
triples.

A *field with additional structure* is a field `K` together with an `L`-structure on the set `K`
such that `DefinesRing L K` holds. A *minimal field* is a minimal structure whose universe is a
field `K` and in which the field operations are definable with parameters. This is the condition
`DefinesRing L K` together with `L.IsMinimal K`. The language `L` need not contain symbols
for the operations. The subtraction, the division and the elements `0` and `1` do not occur in the
condition, because they are definable from the addition and the multiplication. Two special cases
are a field as a structure for the language of rings (`P0095.definesRing_ring`) and an expansion of
this structure by further functions and relations (`P0095.DefinesRing.of_isExpansionOn`). -/
class DefinesRing (L : Language.{u, v}) (R : Type w) [Add R] [Mul R] [L.Structure R] : Prop where
  /-- The graph of the addition is definable with parameters. -/
  definable_add : (univ : Set R).Definable L {v : Fin 3 → R | v 0 + v 1 = v 2}
  /-- The graph of the multiplication is definable with parameters. -/
  definable_mul : (univ : Set R).Definable L {v : Fin 3 → R | v 0 * v 1 = v 2}

section Calculus

variable {L : Language.{u, v}} {R : Type w} [L.Structure R] {X : Type*} [DefinableSpace L R X]

/-- A binary operation with a definable graph can be applied to definable functions. -/
theorem definableMap_op {op : R → R → R}
    (hop : (univ : Set R).Definable L {v : Fin 3 → R | op (v 0) (v 1) = v 2}) {f g : X → R}
    (hf : L.DefinableMap R f) (hg : L.DefinableMap R g) :
    L.DefinableMap R fun x => op (f x) (g x) := by
  refine DefinableMap.of_graph ?_
  have h := (definableMap_iff_definable.2 hop).comp (X := X × R)
    (g := fun p => ![f p.1, g p.1, p.2]) (by fun_prop)
  simpa using h

/-- A binary relation that is a definable set of pairs can be applied to definable functions. -/
theorem definableMap_of_definable₂ {r : R → R → Prop}
    (hr : (univ : Set R).Definable L {v : Fin 2 → R | r (v 0) (v 1)}) :
    L.DefinableMap R fun p : R × R => r p.1 p.2 := by
  simpa using (definableMap_iff_definable.2 hr).comp (X := R × R) (g := fun p => ![p.1, p.2])
    (by fun_prop)

section

variable [Add R] [Mul R] [DefinesRing L R]

@[fun_prop]
theorem definableMap_add {f g : X → R} (hf : L.DefinableMap R f) (hg : L.DefinableMap R g) :
    L.DefinableMap R fun x => f x + g x :=
  definableMap_op (op := fun a b => a + b) DefinesRing.definable_add hf hg

@[fun_prop]
theorem definableMap_mul {f g : X → R} (hf : L.DefinableMap R f) (hg : L.DefinableMap R g) :
    L.DefinableMap R fun x => f x * g x :=
  definableMap_op (op := fun a b => a * b) DefinesRing.definable_mul hf hg

end

@[fun_prop]
theorem definableMap_sub [NonUnitalRing R] [DefinesRing L R] {f g : X → R}
    (hf : L.DefinableMap R f) (hg : L.DefinableMap R g) :
    L.DefinableMap R fun x => f x - g x := by
  refine DefinableMap.of_graph ?_
  simp only [sub_eq_iff_eq_add]
  fun_prop

@[fun_prop]
theorem definableMap_neg [NonUnitalRing R] [DefinesRing L R] {f : X → R}
    (hf : L.DefinableMap R f) : L.DefinableMap R fun x => -f x := by
  simp only [← zero_sub (f _)]
  fun_prop

@[fun_prop]
theorem definableMap_pow [Ring R] [DefinesRing L R] {f : X → R} (hf : L.DefinableMap R f) (n : ℕ) :
    L.DefinableMap R fun x => f x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using DefinableMap.const 1
  | succ n ih => simpa only [pow_succ] using definableMap_mul ih hf

end Calculus

/-! ### Definable conditions in minimal structures

For a condition `p` on the elements of `M`, Mathlib's `∀ᶠ x in cofinite, p x` says that `p x` holds
for all but finitely many `x`. -/

section Minimal

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {p : M → Prop}

/-- In a minimal structure, every definable condition holds for only finitely many elements, or it
fails for only finitely many elements. -/
theorem _root_.FirstOrder.Language.IsMinimal.finite_or_finite (h : L.IsMinimal M)
    (hp : L.DefinableMap M p) : {x | p x}.Finite ∨ {x | ¬p x}.Finite :=
  h.2 _ (definableMap_iff_definable₁.1 hp)

theorem _root_.FirstOrder.Language.IsMinimal.eventually_iff_infinite (h : L.IsMinimal M)
    (hp : L.DefinableMap M p) : (∀ᶠ x in cofinite, p x) ↔ {x | p x}.Infinite := by
  have := h.infinite
  refine ⟨fun hev hfin => ?_, fun hinf => (h.finite_or_finite hp).resolve_left hinf⟩
  obtain ⟨x, hx, hx'⟩ := (hev.and hfin.eventually_cofinite_notMem).exists
  exact hx' hx

theorem _root_.FirstOrder.Language.IsMinimal.not_eventually_iff (h : L.IsMinimal M)
    (hp : L.DefinableMap M p) : (¬∀ᶠ x in cofinite, p x) ↔ ∀ᶠ x in cofinite, ¬p x := by
  rw [h.eventually_iff_infinite hp, Set.not_infinite, eventually_cofinite]
  simp

variable {R : Type w} [L.Structure R] [NonUnitalRing R]

/-- Let `p` be a definable condition on the elements of a minimal ring. It holds for all but
finitely many elements if and only if the set that it defines and one of its translates cover the
ring. -/
theorem _root_.FirstOrder.Language.IsMinimal.eventually_iff_exists_translate (h : L.IsMinimal R)
    {p : R → Prop} (hp : L.DefinableMap R p) :
    (∀ᶠ x in cofinite, p x) ↔ ∃ t, ∀ x, p x ∨ p (x - t) := by
  have := h.infinite
  constructor
  · intro hev
    have hfin : {x | ¬p x}.Finite := hev
    obtain ⟨t, ht⟩ := (hfin.image2 (fun a b => a - b) hfin).exists_notMem
    refine ⟨t, fun x => ?_⟩
    by_contra! hc
    exact ht ⟨x, hc.1, x - t, hc.2, sub_sub_cancel x t⟩
  · rintro ⟨t, ht⟩
    refine (h.finite_or_finite hp).resolve_left fun hfin => Set.infinite_univ (α := R) ?_
    refine (hfin.union (hfin.image fun x => x + t)).subset fun x _ => ?_
    rcases ht x with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨x - t, hx, sub_add_cancel x t⟩

/-- In a minimal ring, the quantifier "for all but finitely many" preserves definability. If
`h : L.IsMinimal R` is among the hypotheses, then `fun_prop (disch := assumption)` uses this. -/
@[fun_prop]
theorem definableMap_eventually [DefinesRing L R] (h : L.IsMinimal R) {X : Type*}
    [DefinableSpace L R X] {p : X → R → Prop}
    (hp : L.DefinableMap R fun x : X × R => p x.1 x.2) :
    L.DefinableMap R fun x => ∀ᶠ y in cofinite, p x y := by
  intro ι _ q hq
  have hq' : L.DefinableMap R q := fun κ _ g hg => DefinableSpace.isPlot_comp hq hg
  have hpq : L.DefinableMap R fun w : (ι → R) × R => p (q w.1) w.2 :=
    hp.comp (g := fun w : (ι → R) × R => (q w.1, w.2)) (by fun_prop)
  have key (v : ι → R) :
      (∀ᶠ y in cofinite, p (q v) y) ↔ ∃ t, ∀ y, p (q v) y ∨ p (q v) (y - t) :=
    h.eventually_iff_exists_translate (hpq.comp (g := fun y => (v, y)) (by fun_prop))
  have h₁ : L.DefinableMap R fun x : ((ι → R) × R) × R => p (q x.1.1) x.2 :=
    hpq.comp (g := fun x : ((ι → R) × R) × R => (x.1.1, x.2)) (by fun_prop)
  have h₂ : L.DefinableMap R fun x : ((ι → R) × R) × R => p (q x.1.1) (x.2 - x.1.2) :=
    hpq.comp (g := fun x : ((ι → R) × R) × R => (x.1.1, x.2 - x.1.2)) (by fun_prop)
  have h₃ : L.DefinableMap R fun v : ι → R => ∀ᶠ y in cofinite, p (q v) y := by
    simp only [key]
    exact .exists_elem (.forall_elem (h₁.or h₂))
  exact h₃ ι (fun v => v) fun _ => DefinableFun.proj L

example [DefinesRing L R] (h : L.IsMinimal R) (r : R → R → Prop)
    (hr : L.DefinableMap R fun x : R × R => r x.1 x.2) (a : R) :
    L.DefinableMap R fun x => ∀ᶠ y in cofinite, ∃ z, r x (y * z) ∧ ¬r y a := by
  fun_prop (disch := assumption)

end Minimal

/-! ### Definable sets with parameters -/

section Parameters

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Finitely many definable sets can be defined with the same finite tuple of parameters. -/
theorem exists_formula_of_definable {J : Type} [Finite J] {α : J → Type} {S : ∀ j, Set (α j → M)}
    (hS : ∀ j, (univ : Set M).Definable L (S j)) :
    ∃ (n : ℕ) (c : Fin n → M) (φ : ∀ j, L.Formula (Fin n ⊕ α j)),
      ∀ j v, v ∈ S j ↔ (φ j).Realize (Sum.elim c v) := by
  choose A hA hAS using fun j => definable_iff_finitely_definable.1 (hS j)
  have hfin : (⋃ j, (A j : Set M)).Finite := finite_iUnion fun j => (A j).finite_toSet
  have hS' (j : J) : (⋃ j, (A j : Set M)).Definable L (S j) :=
    (hAS j).mono (subset_iUnion (fun j => (A j : Set M)) j)
  choose φ hφ using fun j => definable_iff_exists_formula_sum.1 (hS' j)
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (⋃ j, (A j : Set M))
  refine ⟨n, fun i => e.symm i, fun j => (φ j).relabel (Sum.map e id), fun j v => ?_⟩
  rw [Formula.realize_relabel, hφ j]
  refine iff_of_eq (congrArg (φ j).Realize ?_)
  ext (a | a) <;> simp

/-- Let `e` be a map to `M` with a definable image. If an operation on the domain of `e` corresponds
to the restriction of a definable operation on `M`, then its graph is mapped to a definable set. -/
theorem definable_graph_of_comp {N : Type*} {e : N → M} (he : (univ : Set M).Definable₁ L (range e))
    {op : N → N → N} {op' : M → M → M} (hop' : L.DefinableMap M fun p : M × M => op' p.1 p.2)
    (h : ∀ a b, e (op a b) = op' (e a) (e b)) : (univ : Set M).Definable L
      {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)} := by
  have hP : L.DefinableMap M (· ∈ range e) := definableMap_iff_definable₁.2 he
  have key : {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)} =
      {v : Fin 3 → M | v 0 ∈ range e ∧ v 1 ∈ range e ∧ v 2 = op' (v 0) (v 1)} := by
    ext v
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      exact ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩, by rw [hab, h, ha, hb]⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
      exact ⟨a, b, ha.symm, hb.symm, by rw [hab, ← ha, ← hb, h]⟩
  rw [key]
  exact definableMap_iff_definable.1 ((hP.comp (.apply 0)).and ((hP.comp (.apply 1)).and
    (.eq (.apply 2) (hop'.comp (.prodMk (.apply 0) (.apply 1))))))

end Parameters

/-! ### Uniformly definable families -/

section Families

variable (L : Language.{u, v}) {M : Type w} [L.Structure M]

/-- A family `𝓕` of subsets of a structure `M` is *uniformly definable* if there are a natural
number `n`, a definable set `Y` of `n`-tuples and a definable set `Φ` of `(n + 1)`-tuples such that
the members of `𝓕` are the sets `{x | (x, c) ∈ Φ}` for the tuples `c` in `Y`. Definable means
definable with parameters. In other words, the members of `𝓕` are the sets that a formula `φ(x, c)`
defines, where `c` runs through a definable set of tuples. -/
def IsUniformlyDefinable (𝓕 : Set (Set M)) : Prop :=
  ∃ (n : ℕ) (Y : Set (Fin n → M)) (Φ : Set (Fin (n + 1) → M)),
    (univ : Set M).Definable L Y ∧ (univ : Set M).Definable L Φ ∧
      ∀ S : Set M, S ∈ 𝓕 ↔ ∃ c ∈ Y, S = {x | Matrix.vecCons x c ∈ Φ}

variable {L}

/-- A uniformly definable family is given by a definable map from tuples to sets. -/
theorem IsUniformlyDefinable.exists_definableMap {𝓕 : Set (Set M)}
    (h : IsUniformlyDefinable L 𝓕) :
    ∃ (n : ℕ) (Y : (Fin n → M) → Prop) (Φ : (Fin n → M) → Set M), L.DefinableMap M Y ∧
      L.DefinableMap M Φ ∧ ∀ S : Set M, S ∈ 𝓕 ↔ ∃ c, Y c ∧ S = Φ c := by
  obtain ⟨n, Y, Φ, hY, hΦ, h⟩ := h
  exact ⟨n, (· ∈ Y), fun c => {x | Matrix.vecCons x c ∈ Φ}, definableMap_iff_definable.2 hY,
    .ofPred ((definableMap_iff_definable.2 hΦ).comp (.vecCons .snd .fst)), h⟩

/-- A definable map from tuples to sets gives a uniformly definable family. -/
theorem isUniformlyDefinable_of_definableMap {α : Type} [Finite α] {Y : (α → M) → Prop}
    {Φ : (α → M) → Set M} (hY : L.DefinableMap M Y) (hΦ : L.DefinableMap M Φ) :
    IsUniformlyDefinable L {S | ∃ c, Y c ∧ S = Φ c} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨n, {c | Y fun a => c (e a)}, {w | w 0 ∈ Φ fun a => w (e a).succ},
    definableMap_iff_definable.1 (hY.comp (g := fun (c : Fin n → M) a => c (e a)) (by fun_prop)),
    definableMap_iff_definable.1 (.mem (hΦ.comp (g := fun (w : Fin (n + 1) → M) a => w (e a).succ)
      (by fun_prop)) (by fun_prop)), fun S => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c ∘ e.symm, by simpa using hc, by ext x; simp⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun a => c (e a), hc, by ext x; simp⟩

/-- If the family of all finite subsets of `M` is uniformly definable, then the quantifier "there is
a finite subset `E` of `M`" preserves definability. -/
theorem definableMap_exists_finite (h : IsUniformlyDefinable L {S : Set M | S.Finite}) {X : Type*}
    [DefinableSpace L M X] {P : X → Set M → Prop}
    (hP : L.DefinableMap M fun x : X × Set M => P x.1 x.2) :
    L.DefinableMap M fun x => ∃ E : Set M, E.Finite ∧ P x E := by
  obtain ⟨n, Y, Φ, hY, hΦ, h⟩ := h.exists_definableMap
  have key (x : X) : (∃ E : Set M, E.Finite ∧ P x E) ↔ ∃ c, Y c ∧ P x (Φ c) :=
    ⟨fun ⟨E, hE, hx⟩ => by
      obtain ⟨c, hc, rfl⟩ := (h E).1 hE
      exact ⟨c, hc, hx⟩, fun ⟨c, hc, hx⟩ => ⟨Φ c, (h _).2 ⟨c, hc, rfl⟩, hx⟩⟩
  simp only [key]
  exact .exists_tuple ((hY.comp .snd).and (hP.comp (.prodMk .fst (hΦ.comp .snd))))

/-- Suppose that the family of all finite subsets of `M` is uniformly definable. Let `s` be a
definable function from `M` to `M`, and let `e` be an element such that the elements `e`, `s e`,
`s (s e)`, … are distinct. Then the set of these elements is definable. An element `m` belongs to it
if and only if there is a finite set `E` that contains `e` and, for every `x` in `E` other than `m`,
also `s x`. -/
theorem definableMap_exists_iterate (h : IsUniformlyDefinable L {S : Set M | S.Finite}) {s : M → M}
    (hs : L.DefinableMap M s) {e : M} (he : Function.Injective fun n : ℕ => s^[n] e) :
    L.DefinableMap M fun m => ∃ n : ℕ, s^[n] e = m := by
  have key (m : M) : (∃ n : ℕ, s^[n] e = m) ↔
      ∃ E : Set M, E.Finite ∧ e ∈ E ∧ ∀ x, x ∈ E → x ≠ m → s x ∈ E := by
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨(fun k => s^[k] e) '' Iic n, (finite_Iic n).image _, ⟨0, by simp, rfl⟩, ?_⟩
      rintro _ ⟨k, hk, rfl⟩ hne
      exact ⟨k + 1, Nat.succ_le_of_lt (lt_of_le_of_ne hk fun h => hne (h ▸ rfl)),
        Function.iterate_succ_apply' s k e⟩
    · rintro ⟨E, hE, he₀, hstep⟩
      by_contra hm
      have hall (n : ℕ) : s^[n] e ∈ E := by
        induction n with
        | zero => exact he₀
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hstep _ ih fun h => hm ⟨n, h⟩
      exact infinite_range_of_injective he (hE.subset (range_subset_iff.2 hall))
  simp only [key]
  exact definableMap_exists_finite h (by fun_prop)

end Families

/-! ### Definability in two languages -/

section TwoLanguages

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w} [L.Structure M]
  [L'.Structure M]

/-- Let `M` be a structure for two languages `L` and `L'`, and suppose that the functions and the
relations that are named by the symbols of `L'` are definable in `L` with parameters. Then every
condition that is given by a formula of `L'` is definable in `L` with parameters. -/
theorem definableMap_realize
    (hfun : ∀ {n : ℕ} (f : L'.Functions n),
      L.DefinableMap M fun v : Fin n → M => Structure.funMap f v)
    (hrel : ∀ {n : ℕ} (r : L'.Relations n),
      L.DefinableMap M fun v : Fin n → M => Structure.RelMap r v)
    {X : Type w} [DefinableSpace L M X] {ι : Type*} {n : ℕ} (φ : L'.BoundedFormula ι n)
    {a : X → ι → M} {b : X → Fin n → M} (ha : L.DefinableMap M a) (hb : L.DefinableMap M b) :
    L.DefinableMap M fun x => φ.Realize (a x) (b x) := by
  have hterm {Y : Type w} [DefinableSpace L M Y] {κ : Type _} (t : L'.Term κ) {c : Y → κ → M}
      (hc : L.DefinableMap M c) : L.DefinableMap M fun y => t.realize (c y) := by
    induction t with
    | var i => exact (DefinableMap.apply i).comp hc
    | func f ts ih => exact (hfun f).comp (.pi ih)
  induction φ generalizing X with
  | falsum => exact .const_prop False
  | equal t₁ t₂ =>
    exact .eq (hterm t₁ (.pi (Sum.rec (fun i => (DefinableMap.apply i).comp ha)
      fun i => (DefinableMap.apply i).comp hb))) (hterm t₂ (.pi (Sum.rec
        (fun i => (DefinableMap.apply i).comp ha) fun i => (DefinableMap.apply i).comp hb)))
  | rel r ts =>
    exact (hrel r).comp (.pi fun j => hterm (ts j) (.pi (Sum.rec
      (fun i => (DefinableMap.apply i).comp ha) fun i => (DefinableMap.apply i).comp hb)))
  | imp φ₁ φ₂ ih₁ ih₂ => exact (ih₁ ha hb).imp (ih₂ ha hb)
  | all φ ih =>
    exact .forall_elem (ih (ha.comp .fst) (.finSnoc (hb.comp .fst) .snd))

/-- Let `M` be a structure for two languages `L` and `L'`, and suppose that the functions and the
relations that are named by the symbols of `L'` are definable in `L` with parameters. Then every set
of finite tuples that is definable in `L'` with parameters is definable in `L` with parameters. -/
theorem definable_of_definable
    (hfun : ∀ {n : ℕ} (f : L'.Functions n),
      L.DefinableMap M fun v : Fin n → M => Structure.funMap f v)
    (hrel : ∀ {n : ℕ} (r : L'.Relations n),
      L.DefinableMap M fun v : Fin n → M => Structure.RelMap r v)
    {α : Type} [Finite α] {S : Set (α → M)} (hS : (univ : Set M).Definable L' S) :
    (univ : Set M).Definable L S := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hS
  exact definableMap_iff_definable.1 (definableMap_realize hfun hrel φ (X := α → M)
    (.pi (Sum.rec (fun a => .const _) fun i => .apply i)) (.pi fun i => i.elim0))

end TwoLanguages

/-! ### The field operations -/

section Reduct

/-- Every field is a field with additional structure, for the language of rings. -/
instance definesRing_ring (K : Type w) [Field K] [CompatibleRing K] :
    DefinesRing Language.ring K where
  definable_add := def_eq (by fun_prop) (by fun_prop)
  definable_mul := def_eq (by fun_prop) (by fun_prop)

/-- A structure for a larger language is a field with additional structure if the symbols `+` and
`*` of the language of rings have their usual meaning in it. -/
theorem DefinesRing.of_isExpansionOn {K : Type w} [Field K] [CompatibleRing K]
    {L : Language.{u, v}} [L.Structure K] (φ : Language.ring →ᴸ L) [φ.IsExpansionOn K] :
    DefinesRing L K where
  definable_add := (DefinesRing.definable_add (L := Language.ring) (R := K)).map_expansion φ
  definable_mul := (DefinesRing.definable_mul (L := Language.ring) (R := K)).map_expansion φ

variable {K : Type w} [Field K] {L : Language.{u, v}} [L.Structure K] [DefinesRing L K]

/-- Every set that is definable in the field `K` is definable in a structure in which the field
operations are definable. -/
theorem definable_of_definable_ring [CompatibleRing K] {α : Type} [Finite α] {S : Set (α → K)}
    (hS : (univ : Set K).Definable Language.ring S) : (univ : Set K).Definable L S := by
  refine definable_of_definable (fun f => ?_) (fun r => by cases r) hS
  cases f <;> simp <;> fun_prop

/-- A minimal field with additional structure is minimal as a field. -/
theorem isMinimal_ring [CompatibleRing K] (h : L.IsMinimal K) : Language.ring.IsMinimal K :=
  ⟨h.1, fun D hD => h.2 D (definable_of_definable_ring hD)⟩

/-- **Podewski's conjecture for fields with additional structure.** Let `K` be a field that is also
a structure for a language `L` in which the field operations are definable with parameters. If `K`
is minimal, that is, if `K` is infinite and every subset of `K` that is definable in the structure
with parameters is finite or cofinite, then `K` is algebraically closed. -/
theorem isAlgClosed_of_isMinimal_of_definesRing (K : Type w) [Field K] (L : Language.{u, v})
    [L.Structure K] [DefinesRing L K] (h : L.IsMinimal K) : IsAlgClosed K := by
  let := compatibleRingOfRing K
  exact isAlgClosed_of_isMinimal K (isMinimal_ring h)

/-- The same theorem with all definitions written out. Let `K` be an infinite field that is also a
structure for a language `L`, and suppose that the graphs of the addition and of the multiplication
are definable in this structure with parameters. If every subset of `K` that is definable with
parameters is finite or cofinite, then `K` is algebraically closed. -/
theorem isAlgClosed_of_forall_definable_structure (K : Type w) [Field K] [Infinite K]
    (L : Language.{u, v}) [L.Structure K]
    (hadd : (univ : Set K).Definable L {v : Fin 3 → K | v 0 + v 1 = v 2})
    (hmul : (univ : Set K).Definable L {v : Fin 3 → K | v 0 * v 1 = v 2})
    (h : ∀ D : Set K, (univ : Set K).Definable₁ L D → D.Finite ∨ Dᶜ.Finite) : IsAlgClosed K :=
  have : DefinesRing L K := ⟨hadd, hmul⟩
  isAlgClosed_of_isMinimal_of_definesRing K L ⟨inferInstance, h⟩

end Reduct

end P0095
