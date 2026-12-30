module

public import Formalized.Common.Monster.Types
public import PaperLib.ModelTheory.Classification.Basic
import Mathlib.Data.Finset.Sort
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Indiscernible sequences and arrays with mutually indiscernible rows

Let `I` be a linear order. A sequence of tuples, indexed by `I`, is *indiscernible over* a set `A`
of parameters if all its increasing `n`-tuples of members have the same type over `A`, for every
`n`. This is `FirstOrder.Language.IsIndiscernibleSeq` from PaperLib. The tuples may be infinite.

* `FirstOrder.Language.IsSaturated.exists_isIndiscernibleSeq`: the *standard lemma*. In a saturated
  structure there is, for every sequence `d₀, d₁, …` and every small linear order `I`, a sequence
  indexed by `I` that is indiscernible over a given small set and looks like a subsequence of `d`.
  The proof uses Ramsey's theorem and compactness.
* `FirstOrder.Language.IsSaturated.exists_isIndiscernibleSeq'`: the same without parameters, where
  the given sequence lies in an elementarily equivalent structure.
* `FirstOrder.Language.IsIndiscernibleSeq.sameTypeOver`: two families of members of an indiscernible
  sequence have the same type if their indices are ordered in the same way.
* `FirstOrder.Language.MutuallyIndiscernible`: the rows of an array are mutually indiscernible, that
  is, every row is indiscernible over the other rows.
* `FirstOrder.Language.MutuallyIndiscernible.sameTypeOver`: in such an array one may move the
  indices in all rows at the same time.
* `FirstOrder.Language.IsIndiscernibleSeq.mutuallyIndiscernible`: arrays with mutually indiscernible
  rows are obtained from sequences that are indexed by a lexicographic product.

See K. Tent and M. Ziegler, *A course in model theory*, Section 5.1, and A. Chernikov, *Theories
without the tree property of the second kind*, Ann. Pure Appl. Logic 165 (2014), 695–723, Section 1.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- The product of two types with fewer than `κ` elements has fewer than `κ` elements. -/
theorem _root_.Cardinal.lift_mk_prod_lt {κ : Cardinal.{w}} {ι : Type u₁} {J : Type u₂} (hκ : ℵ₀ ≤ κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ) :
    lift.{w} #(ι × J) < lift.{max u₁ u₂} κ := by
  rw [mk_prod, lift_mul, lift_lift, lift_lift]
  refine mul_lt_of_lt (aleph0_le_lift.2 hκ) ?_ ?_
  · simpa using lift_lt.{_, u₂}.2 hι
  · simpa using lift_lt.{_, u₁}.2 hJ

/-! ### The standard lemma -/

/-- **Ramsey's theorem for finitely many formulas.** For every sequence `d` of tuples and every
finite set `Δ` of formulas there is a subsequence such that every formula in `Δ` has the same truth
value at all increasing tuples of members of the subsequence. -/
theorem exists_strictMono_realize_iff {M : Type w} [L.Structure M] {γ : Type u₁} (d : ℕ → γ → M)
    (Δ : Finset (Σ n : ℕ, L.Formula (Fin n × γ))) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ p ∈ Δ, ∀ f f' : Fin p.1 → ℕ, StrictMono f → StrictMono f' →
      (p.2.Realize (fun x => d (g (f x.1)) x.2) ↔ p.2.Realize fun x => d (g (f' x.1)) x.2) := by
  classical
  induction Δ using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert p Δ _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨c, g', hg', h'⟩ := Set.exists_strictMono_tuple_color
      fun f : Fin p.1 → ℕ => p.2.Realize fun x => d (g (f x.1)) x.2
    refine ⟨g ∘ g', hg.comp hg', fun q hq f f' hf hf' => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact iff_of_eq ((h' f hf).trans (h' f' hf').symm)
    · exact h q hq (g' ∘ f) (g' ∘ f') (hg'.comp hf) (hg'.comp hf')

/-- **The standard lemma.** Let `M` be a `κ`-saturated structure, `A` a set of fewer than `κ`
parameters, and `d₀, d₁, …` a sequence of tuples in `M`. For every linear order `I` with fewer than
`κ` elements there is a sequence `a` in `M`, indexed by `I`, that is indiscernible over `A` and
looks like a subsequence of `d`:
* if a formula `ψ` over `A` is true for `a`, then it is true for `d (h i)`, `i ∈ I`, where `h` is a
  map from `I` to `ℕ` that is strictly increasing on any given finite subset `F` of `I`;
* if a formula `ψ` over `A` is true for all increasing `n`-tuples of members of `d`, then it is true
  for all increasing `n`-tuples of members of `a`.

See K. Tent and M. Ziegler, *A course in model theory*, Section 5.1. -/
theorem IsSaturated.exists_isIndiscernibleSeq {κ : Cardinal.{w}} {M : Type w} [L.Structure M]
    (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ) {γ : Type u₁}
    (hγ : lift.{w} #γ < lift.{u₁} κ) (d : ℕ → γ → M) {I : Type u₂} [LinearOrder I]
    (hI : lift.{w} #I < lift.{u₂} κ) :
    ∃ a : I → γ → M, L.IsIndiscernibleSeq A a ∧
      (∀ (ψ : L[[A]].Formula (I × γ)) (F : Finset I), ψ.Realize (fun x => a x.1 x.2) →
        ∃ h : I → ℕ, StrictMonoOn h F ∧ ψ.Realize fun x => d (h x.1) x.2) ∧
      ∀ (n : ℕ) (ψ : L[[A]].Formula (Fin n × γ)),
        (∀ f : Fin n → ℕ, StrictMono f → ψ.Realize fun x => d (f x.1) x.2) →
          ∀ f : Fin n → I, StrictMono f → ψ.Realize fun x => a (f x.1) x.2 := by
  classical
  -- `P F Δ a` says that `a` has the required properties as far as the indices in the finite set `F`
  -- and, for the indiscernibility, the formulas in the finite set `Δ` are concerned.
  let P (F : Finset I) (Δ : Finset (Σ n : ℕ, L[[A]].Formula (Fin n × γ))) (a : I × γ → M) : Prop :=
    (∃ h : I → ℕ, StrictMonoOn h F ∧ a = fun x => d (h x.1) x.2) ∧
    ∀ p ∈ Δ, ∀ f f' : Fin p.1 → I, StrictMono f → StrictMono f' → (∀ l, f l ∈ F) →
      (∀ l, f' l ∈ F) →
        (p.2.Realize (fun x => a (f x.1, x.2)) ↔ p.2.Realize fun x => a (f' x.1, x.2))
  have hP (F : Finset I) (Δ : Finset (Σ n : ℕ, L[[A]].Formula (Fin n × γ))) : ∃ a, P F Δ a := by
    obtain ⟨g, hg, hΔ⟩ := exists_strictMono_realize_iff d Δ
    -- the element `i` of `F` gets the number of the smaller elements of `F`
    have he : StrictMonoOn (fun i : I => (F.filter (· < i)).card) F := fun i hi j _ hij => by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
      · exact fun l hl => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2.trans hij⟩
      · exact Finset.mem_filter.2 ⟨hi, hij⟩
      · exact fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
    exact ⟨_, ⟨_, hg.comp_strictMonoOn he, rfl⟩, fun p hp f f' hf hf' hfF hfF' =>
      hΔ p hp _ _ (fun l l' hl => he (hfF l) (hfF l') (hf hl))
        fun l l' hl => he (hfF' l) (hfF' l') (hf' hl)⟩
  have hmono {F F' : Finset I} {Δ Δ' : Finset (Σ n : ℕ, L[[A]].Formula (Fin n × γ))} (hF : F ⊆ F')
      (hΔ : Δ ⊆ Δ') {a : I × γ → M} (ha : P F' Δ' a) : P F Δ a :=
    ⟨ha.1.imp fun h hh => ⟨hh.1.mono (Finset.coe_subset.2 hF), hh.2⟩,
      fun p hp f f' hf hf' hfF hfF' => ha.2 p (hΔ hp) f f' hf hf' (fun l => hF (hfF l))
        fun l => hF (hfF' l)⟩
  -- The formulas that follow from these properties are finitely satisfiable.
  obtain ⟨a, ha⟩ := h.exists_realize_withConstants hκ hA (J := I × γ) (lift_mk_prod_lt hκ hI hγ)
    {χ | ∃ F Δ, ∀ a, P F Δ a → χ.Realize a} fun s hs => by
      choose! F Δ hFΔ using hs
      obtain ⟨a, ha⟩ := hP (s.biUnion F) (s.biUnion Δ)
      exact ⟨a, fun χ hχ => hFΔ hχ a
        (hmono (Finset.subset_biUnion_of_mem F hχ) (Finset.subset_biUnion_of_mem Δ hχ) ha)⟩
  refine ⟨fun i y => a (i, y), fun n f f' hf hf' ψ => ?_, fun ψ F hψ => ?_, fun n ψ hψ f hf => ?_⟩
  · have := ha ((ψ.relabel fun x => (f x.1, x.2)).iff (ψ.relabel fun x => (f' x.1, x.2)))
      ⟨Finset.univ.image f ∪ Finset.univ.image f', {⟨n, ψ⟩}, fun a ha => by
        simpa [Formula.realize_relabel, Function.comp_def] using
          ha.2 ⟨n, ψ⟩ (Finset.mem_singleton_self _) f f' hf hf' (by simp) (by simp)⟩
    simpa [Formula.realize_relabel, Function.comp_def] using this
  · by_contra! H
    refine Formula.realize_not.1 (ha ψ.not ⟨F, ∅, ?_⟩) hψ
    rintro _ ⟨⟨h, hh, rfl⟩, -⟩
    exact Formula.realize_not.2 (H h hh)
  · have := ha (ψ.relabel fun x => (f x.1, x.2)) ⟨Finset.univ.image f, ∅, by
      rintro _ ⟨⟨h, hh, rfl⟩, -⟩
      exact Formula.realize_relabel.2
        (hψ (h ∘ f) fun l l' hl => hh (by simp) (by simp) (hf hl))⟩
    simpa [Formula.realize_relabel, Function.comp_def] using this

/-! ### First properties of indiscernible sequences -/

section Sequences

variable {M : Type w} [L.Structure M] {A : Set M} {I : Type u₁} [LinearOrder I] {γ : Type u₂}
  {a : I → γ → M}

/-- Let `a` be a sequence that is indiscernible over `A`. If `e` and `e'` are families of indices,
indexed by an arbitrary type, whose members are ordered in the same way, then the corresponding
families of members of `a` have the same type over `A`. -/
theorem IsIndiscernibleSeq.sameTypeOver (h : L.IsIndiscernibleSeq A a) {J : Type*} {e e' : J → I}
    (he : ∀ j j', e j < e j' ↔ e' j < e' j') :
    L.SameTypeOver A (fun x : J × γ => a (e x.1) x.2) fun x => a (e' x.1) x.2 := by
  classical
  refine sameTypeOver_iff_withConstants.2 (SameType.of_finset fun s => ?_)
  -- `o` enumerates the indices `e j` that occur in the finite set `s`
  let F : Finset I := s.image fun x => e x.1
  let o : Fin F.card ↪o I := F.orderEmbOfFin rfl
  have ho (x : s) : ∃ l, o l = e x.1.1 := by
    have : e x.1.1 ∈ Set.range o := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ x.2)
    exact this
  have ho' (l : Fin F.card) : ∃ x : s, e x.1.1 = o l := by
    obtain ⟨x, hx, hxl⟩ := Finset.mem_image.1 (F.orderEmbOfFin_mem rfl l)
    exact ⟨⟨x, hx⟩, hxl⟩
  choose ρ hρ using ho
  choose τ hτ using ho'
  have key := h _ o (fun l => e' (τ l).1.1) o.strictMono fun l l' hl =>
    (he _ _).1 (by rw [hτ, hτ]; exact o.strictMono hl)
  have hρτ (x : s) : e' (τ (ρ x)).1.1 = e' x.1.1 := by
    have : e (τ (ρ x)).1.1 = e x.1.1 := (hτ _).trans (hρ x)
    exact le_antisymm (not_lt.1 fun h => ((he _ _).2 h).ne' this)
      (not_lt.1 fun h => ((he _ _).2 h).ne this)
  intro ψ
  have := key (ψ.relabel fun x => (ρ x, x.1.2))
  simpa only [Formula.realize_relabel, Function.comp_def, hρ, hρτ] using this

/-- Without parameters, a sequence is indiscernible if and only if any two increasing `n`-tuples of
its members have the same type. -/
theorem isIndiscernibleSeq_empty_iff : L.IsIndiscernibleSeq (∅ : Set M) a ↔
    ∀ (n : ℕ) (f f' : Fin n → I), StrictMono f → StrictMono f' →
      L.SameType (fun x : Fin n × γ => a (f x.1) x.2) fun x => a (f' x.1) x.2 :=
  forall₅_congr fun _ _ _ _ _ => sameTypeOver_iff_withConstants.symm.trans sameTypeOver_empty_iff

/-- **The standard lemma for a sequence in another structure.** Let `M` be `κ`-saturated, let `N` be
elementarily equivalent to `M`, and let `d₀, d₁, …` be a sequence of tuples in `N`. For every small
linear order `I` there is an indiscernible sequence `a` in `M`, indexed by `I`, that looks like a
subsequence of `d`:
* if the formula `ψ` is true for `a`, then it is true for `d (h i)`, `i ∈ I`, where `h` is a map
  from `I` to `ℕ` that is strictly increasing on any given finite subset `F` of `I`;
* if the formula `ψ` is true for all increasing `n`-tuples of members of `d`, then it is true for
  all increasing `n`-tuples of members of `a`. -/
theorem IsSaturated.exists_isIndiscernibleSeq' {κ : Cardinal.{w}} (h : L.IsSaturated κ M)
    (hκ : ℵ₀ ≤ κ) {N : Type u₃} [L.Structure N] [Nonempty N] (hNM : N ≅[L] M) (d : ℕ → γ → N)
    (hI : lift.{w} #(I × γ) < lift.{max u₁ u₂} κ) :
    ∃ a : I → γ → M, L.IsIndiscernibleSeq ∅ a ∧
      (∀ (ψ : L.Formula (I × γ)) (F : Finset I), ψ.Realize (fun x => a x.1 x.2) →
        ∃ h : I → ℕ, StrictMonoOn h F ∧ ψ.Realize fun x => d (h x.1) x.2) ∧
      ∀ (n : ℕ) (ψ : L.Formula (Fin n × γ)),
        (∀ f : Fin n → ℕ, StrictMono f → ψ.Realize fun x => d (f x.1) x.2) →
          ∀ f : Fin n → I, StrictMono f → ψ.Realize fun x => a (f x.1) x.2 := by
  -- We find the sequence in a monster model that extends `N` and copy it into `M`.
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{u, v, u₃, max u₁ u₂} (L := L) N
    (Order.succ (max ℵ₀ (max (lift.{max u v u₂ u₃} #I) (lift.{max u v u₁ u₃} #γ))))
  have hsucc := Order.lt_succ (max ℵ₀ (max (lift.{max u v u₂ u₃} #I) (lift.{max u v u₁ u₃} #γ)))
  obtain ⟨a, ha, hψ, hψ'⟩ := h𝕄.isSaturated.exists_isIndiscernibleSeq
    ((le_max_left _ _).trans hsucc.le) (A := ∅) (by simp) (γ := γ) (by simp)
    (fun n y => f (d n y)) (I := I) (by simp)
  have hempty : L.SameType (Empty.elim : Empty → 𝕄) (Empty.elim : Empty → M) := fun φ => by
    have := (f.elementarilyEquivalent.symm.trans hNM).realize_sentence φ
    rwa [Sentence.Realize, Sentence.Realize, Subsingleton.elim (default : Empty → 𝕄) Empty.elim,
      Subsingleton.elim (default : Empty → M) Empty.elim] at this
  obtain ⟨b, hb⟩ := h.exists_sameType_sumElim hκ (lift_mk_lt_of_finite hκ) hI hempty
    fun x : I × γ => a x.1 x.2
  have hb : L.SameType (fun x : I × γ => a x.1 x.2) b := hb.comp Sum.inr
  let ι := L.lhomWithConstants (∅ : Set 𝕄)
  refine ⟨fun i y => b (i, y), isIndiscernibleSeq_empty_iff.2 fun n g g' hg hg' => ?_,
    fun ψ F hψb => ?_, fun n ψ hψd g hg => ?_⟩
  · exact ((hb.comp fun x : Fin n × γ => (g x.1, x.2)).symm.trans
      (isIndiscernibleSeq_empty_iff.1 ha n g g' hg hg')).trans
        (hb.comp fun x : Fin n × γ => (g' x.1, x.2))
  · obtain ⟨g, hg, hgψ⟩ := hψ (ι.onFormula ψ) F ((LHom.realize_onFormula _ ψ).2 ((hb ψ).2 hψb))
    exact ⟨g, hg, (f.map_formula ψ _).1 ((LHom.realize_onFormula _ ψ).1 hgψ)⟩
  · exact (hb.comp (fun x : Fin n × γ => (g x.1, x.2)) ψ).1 ((LHom.realize_onFormula _ ψ).1
      (hψ' n (ι.onFormula ψ) (fun g hg => (LHom.realize_onFormula _ ψ).2
        ((f.map_formula ψ _).2 (hψd g hg))) g hg))

end Sequences

/-! ### Mutually indiscernible rows -/

section Arrays

variable {M : Type w} [L.Structure M] {A : Set M} {I J β : Type*}

variable (L A) in
/-- The rows of an array `a i j` of tuples are **mutually indiscernible** over the set `A`: every
row is indiscernible over `A` together with all entries of the other rows. -/
def MutuallyIndiscernible [LinearOrder J] (a : I → J → β → M) : Prop :=
  ∀ i, L.IsIndiscernibleSeq (A ∪ {m | ∃ i' ≠ i, ∃ j y, a i' j y = m}) (a i)

/-- In an array with mutually indiscernible rows, we may move the indices in all rows at the same
time, as long as we keep the order in every row. -/
theorem MutuallyIndiscernible.sameTypeOver [LinearOrder J] {a : I → J → β → M}
    (h : L.MutuallyIndiscernible A a) {K : Type*} {e e' : I → K → J}
    (he : ∀ i k k', e i k < e i k' ↔ e' i k < e' i k') :
    L.SameTypeOver A (fun x : I × K × β => a x.1 (e x.1 x.2.1) x.2.2)
      fun x => a x.1 (e' x.1 x.2.1) x.2.2 := by
  classical
  -- We move one row after the other. First we move finitely many rows.
  have key (s : Finset I) : L.SameTypeOver A (fun x : I × K × β => a x.1 (e x.1 x.2.1) x.2.2)
      fun x => a x.1 ((if x.1 ∈ s then e' x.1 else e x.1) x.2.1) x.2.2 := by
    induction s using Finset.induction_on with
    | empty => simpa using SameTypeOver.refl _ _
    | insert i s hi ih =>
      refine ih.trans fun φ => ?_
      let ρ : (I × K × β) ⊕ A → (K × β) ⊕ ({x : I × K × β // x.1 ≠ i} ⊕ A) :=
        Sum.elim (fun x => if hx : x.1 = i then .inl x.2 else .inr (.inl ⟨x, hx⟩))
          fun c => .inr (.inr c)
      have := ((h i).sameTypeOver (he i)).realize_iff (φ.relabel ρ)
        (Sum.elim (fun ⟨x, _⟩ => a x.1 ((if x.1 ∈ s then e' x.1 else e x.1) x.2.1) x.2.2) (↑))
        (by
          rintro (⟨x, hx⟩ | c)
          · exact Or.inr ⟨x.1, hx, _, _, rfl⟩
          · exact Or.inl c.2)
      rw [Formula.realize_relabel, Formula.realize_relabel] at this
      convert this using 2
      · funext x
        rcases x with ⟨i', k, y⟩ | c
        · by_cases hx : i' = i
          · subst hx
            simp [ρ, hi]
          · simp [ρ, hx]
        · rfl
      · funext x
        rcases x with ⟨i', k, y⟩ | c
        · by_cases hx : i' = i
          · subst hx
            simp [ρ]
          · simp [ρ, hx]
        · rfl
  refine sameTypeOver_iff_withConstants.2 (SameType.of_finset fun s => ?_)
  have := (show L[[A]].SameType _ _ from
    sameTypeOver_iff_withConstants.1 (key (s.image Prod.fst))).comp (Subtype.val : s → I × K × β)
  convert this using 1
  · rfl
  · funext x
    have hx : x.1.1 ∈ s.image Prod.fst := Finset.mem_image_of_mem _ x.2
    simp only [Function.comp_apply, hx, ite_true]

/-- **Many rows from one sequence.** Let `d` be a sequence, indexed by the lexicographic product of
`I` and `J`, of tuples each of which has a part for every `i ∈ I`. If `d` is indiscernible over `A`,
then the array whose entry at the place `(i, j)` is the part of `d (i, j)` for `i` has mutually
indiscernible rows over `A`. -/
theorem IsIndiscernibleSeq.mutuallyIndiscernible [LinearOrder I] [LinearOrder J]
    {d : I ×ₗ J → I × β → M} (h : L.IsIndiscernibleSeq A d) :
    L.MutuallyIndiscernible A fun i j y => d (toLex (i, j)) (i, y) := by
  classical
  intro i n f f' hf hf'
  let e (f : Fin n → J) : Fin n ⊕ {p : I × J // p.1 ≠ i} → I ×ₗ J :=
    Sum.elim (fun l => toLex (i, f l)) fun p => toLex p.1
  have he : ∀ x x', e f x < e f x' ↔ e f' x < e f' x' := by
    rintro (l | ⟨p, hp⟩) (l' | ⟨p', hp'⟩)
    · simp [e, Prod.Lex.toLex_lt_toLex, hf.lt_iff_lt, hf'.lt_iff_lt]
    · simp [e, Prod.Lex.toLex_lt_toLex, hp'.symm]
    · simp [e, Prod.Lex.toLex_lt_toLex, hp]
    · exact Iff.rfl
  have key := h.sameTypeOver he
  refine sameTypeOver_iff_withConstants.1 ?_
  -- every parameter is in `A` or an entry of another row
  have hρ (c : ↥(A ∪ {m | ∃ i' ≠ i, ∃ j y, d (toLex (i', j)) (i', y) = m})) :
      ∃ x : ((Fin n ⊕ {p : I × J // p.1 ≠ i}) × I × β) ⊕ A, ∀ f : Fin n → J,
        Sum.elim (fun x => d (e f x.1) x.2) (↑) x = (c : M) := by
    obtain ⟨c, hc | ⟨i', hi', j, y, rfl⟩⟩ := c
    · exact ⟨.inr ⟨c, hc⟩, fun _ => rfl⟩
    · exact ⟨.inl (.inr ⟨(i', j), hi'⟩, i', y), fun _ => rfl⟩
  choose ρ hρ using hρ
  have := SameType.comp key (Sum.elim (fun x : Fin n × β => .inl (.inl x.1, i, x.2)) ρ)
  change L.SameType (Sum.elim _ _) (Sum.elim _ _)
  convert this using 1
  · funext x
    rcases x with x | c
    exacts [rfl, (hρ c f).symm]
  · funext x
    rcases x with x | c
    exacts [rfl, (hρ c f').symm]

end Arrays

end FirstOrder.Language
