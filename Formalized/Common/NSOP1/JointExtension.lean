module

public import Formalized.Common.NSOP1.TwoModels
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Joint extension over a model

Let `𝕄` be a monster model in which no formula has the property SOP₁, and let `M` be a small model.
The existence axiom is not needed in this file.

* `FirstOrder.Language.KimIndepModel.exists_fixes_forall`: **joint extension.** Suppose that `Y` is
  Kim-independent over `M` from each of the sets `D i`. Then each small set `W` has a copy `W'` over
  `M ∪ Y` such that `Y ∪ W'` is Kim-independent over `M` from each of the sets `D i`.
* `FirstOrder.Language.KimIndepModel.exists_isModelSet_three`: if `Y` is Kim-independent over `M`
  from each of three sets, then some small model that contains `M ∪ Y` has the same property.
* `FirstOrder.Language.kimSmall.exists_card`: if `φ(x; d)` Kim-divides over `M`, then there is a
  number `k` such that no tuple satisfies all formulas `φ(x; e₀), …, φ(x; eₖ₋₁)` if the tuples `eᵢ`
  have the type of `d` over `M` and each of them is Kim-independent from the earlier ones.

For one set `D` joint extension follows from extension and symmetry. The difficulty is that `Y` need
not be Kim-independent from the union of the sets `D i`. For example, let `y` and `d` be elements of
a group. Then `y` can be Kim-independent over `M` from `d` and from `y * d`, but it is definable
over `d` and `y * d`. If the existence axiom is true in `𝕄`, then there is a copy of `W` over
`M ∪ Y` that is independent from the union of the sets `D i` over `M ∪ Y` in the sense of
nonforking, and one can use `FirstOrder.Language.KimIndepModel.union_of_forkIndep`.

The proof in the general case reduces the theorem to a statement on formulas
(`FirstOrder.Language.KimIndepModel.eq_empty_of_forall_exists_realize`). Let `φ_l(x; d_l)` be
finitely many formulas that Kim-divide over `M`, and suppose that `Y` is Kim-independent over `M`
from each tuple `d_l`. Let `S` be the set of all solutions of a formula over `M ∪ Y`. If each
element of `S` satisfies one of the formulas `φ_l(x; d_l)`, then `S` is empty.

If this is false, then there are arrays of pairs `(cᵢ, c'ᵢ)` that cannot exist if no formula has the
property SOP₁ (`FirstOrder.Language.exists_not_kArray_of_agreeOn`). We construct these arrays from
the last pair to the first one, as in the proof of symmetry in `Formalized.Common.NSOP1.KimModel`.
Each new pair consists of two conjugates over `M ∪ Y` of one of the tuples `d_l`. By extension we
can choose the second one such that it is Kim-independent over `M` from the pairs that we have
already. An automorphism over `M ∪ Y` maps `S` to itself. So an element of `S` that satisfies the
formulas for the old pairs and for the new one also satisfies `φ_l(x; d_l)` for some `l`, and this
tuple `d_l` is used in the next step. The number `l` can depend on the finitely many formulas and
parameters on which `cᵢ` and `c'ᵢ` have to agree. But if no `l` is possible for all finite sets of
formulas and of parameters, then no `l` is possible for the union of finitely many such sets.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {M Y : Set 𝕄} {κ : Cardinal.{w}}
  {n m : ℕ}

/-! ### A bound for Kim-dividing formulas -/

section Bound

variable [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Compactness** for sets `Z 0, Z 1, …` that are type-definable over the small set `E`: if any
finitely many of them have a common element, then all of them have one. -/
theorem exists_forall_mem_of_typeDefinable {ι : Type u₁} [SmallerThan κ ι] {E : Set 𝕄}
    [SmallerThan κ E] {Z : ℕ → Set (ι → 𝕄)} (hZ : ∀ i, E.TypeDefinable L (Z i))
    (h : ∀ k, ∃ x, ∀ i < k, x ∈ Z i) : ∃ x, ∀ i, x ∈ Z i := by
  choose 𝓕 h𝓕 hZ using hZ
  obtain ⟨x, hx⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).sInter_nonempty
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ E) (SmallerThan.lift_mk_lt κ ι)
    (𝓕 := ⋃ i, 𝓕 i) (fun X hX => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hX
      exact h𝓕 i X hi) fun s hs => by
        choose! f hf using fun X (hX : X ∈ s) => mem_iUnion.1 (hs hX)
        obtain ⟨x, hx⟩ := h (s.sup f + 1)
        refine ⟨x, fun X hX => ?_⟩
        have := hx (f X) (Nat.lt_succ_of_le (Finset.le_sup hX))
        rw [hZ] at this
        exact this X (hf X hX)
  refine ⟨x, fun i => ?_⟩
  rw [hZ]
  exact fun X hX => hx X (mem_iUnion.2 ⟨i, hX⟩)

variable [IsNSOP1In L 𝕄] [IsModelSet L M] [SmallerThan κ M]

/-- If `φ(x; d)` Kim-divides over the model `M`, then there is a number `k` such that no tuple
satisfies all formulas `φ(x; e₀), …, φ(x; eₖ₋₁)` if the tuples `eᵢ` have the type of `d` over `M`
and each of them is Kim-independent from the earlier ones. -/
theorem kimSmall.exists_card {φ : L.Formula (Fin n ⊕ Fin m)} {d : Fin m → 𝕄}
    (hφ : kimSmall L 𝕄 M φ d) :
    ∃ k : ℕ, ∀ e : ℕ → Fin m → 𝕄, (∀ i < k, L.ConjOver M d (e i)) →
      (∀ i < k, L.KimIndepModel M (range (e i)) (entries e (Iio i))) →
        ¬ ∃ a, ∀ i < k, φ.Realize (Sum.elim a (e i)) := by
  by_contra! H
  -- by compactness there is an infinite sequence of such tuples with a common solution
  obtain ⟨y, hy⟩ := exists_forall_mem_of_typeDefinable (L := L) (E := M) (Z := fun i =>
    {y : (ℕ × Fin m) ⊕ Fin n → 𝕄 | (L.SameTypeOver M (fun x => y (.inl (i, x))) d ∧
      L.KimIndepModel M (range fun x => y (.inl (i, x)))
        (range fun p : Iio i × Fin m => y (.inl (p.1, p.2)))) ∧
      φ.Realize (Sum.elim (y ∘ Sum.inr) fun x => y (.inl (i, x)))}) (fun i => by
    have h : M.Definable L {y : (ℕ × Fin m) ⊕ Fin n → 𝕄 |
        φ.Realize (Sum.elim (y ∘ Sum.inr) fun x => y (.inl (i, x)))} := by
      refine definable_iff_exists_formula_sum.2 ⟨φ.relabel (Sum.elim (Sum.inr ∘ Sum.inr)
        fun x => Sum.inr (Sum.inl (i, x))), ?_⟩
      ext y
      rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
      rfl
    exact ((typeDefinable_setOf_kimIndepModel M d).preimage_comp (Sum.elim
      (fun x => Sum.inl (i, x)) fun p : Iio i × Fin m => Sum.inl (↑p.1, p.2))).inter
        h.typeDefinable) fun k => by
      obtain ⟨e, he, hi, a, ha⟩ := H k
      refine ⟨Sum.elim (fun p => e p.1 p.2) a, fun i hik =>
        ⟨⟨(he i hik).sameTypeOver.symm, ?_⟩, ha i hik⟩⟩
      have := hi i hik
      rwa [← range_prod_eq_entries] at this
  let z : ℕ → Fin m → 𝕄 := fun i x => y (.inl (i, x))
  have hz (i : ℕ) : L.ConjOver M d (z i) := conjOver_iff_sameTypeOver.2 (hy i).1.1.symm
  refine (kimSmall_iff_of_kimIndepModel_entries (z := z) (fun j => (hz 0).symm.trans (hz j))
    fun j => ?_).1 ((kimSmall_isInvariant.iff_of_conjOver (hz 0)).2 hφ) ⟨_, fun i => (hy i).2⟩
  rw [← range_prod_eq_entries]
  exact (hy j).1.2

end Bound

/-! ### The arrays -/

variable {R : Type*} {φ : R → L.Formula (Fin n ⊕ Fin m)} {d : R → Fin m → 𝕄}
  {S : Set (Fin n → 𝕄)} {W : Set 𝕄} {f : ℕ → R} {N : ℕ}

/-- The object that is constructed by induction on `N`. For each finite set of formulas and each
finite set of parameters, the set `W` contains an array `(c₀, c'₀), …, (c_{N-1}, c'_{N-1})` with the
following properties. Some element of `S` satisfies `φ_l(x; d_l)` for `l = f 0`, and it satisfies
`φ_l(x; cᵢ)` for `l = f (i + 1)` and all `i < N`. The tuple `c'ᵢ` has the type of `d_l` over `M` for
`l = f (i + 1)`, and it is Kim-independent over `M` from the later ones. The tuples `cᵢ` and `c'ᵢ`
agree on the given formulas over the union of the given set, of `d_l` for `l = f 0` and of the
earlier pairs. -/
private def HasJointArray (M : Set 𝕄) (φ : R → L.Formula (Fin n ⊕ Fin m)) (d : R → Fin m → 𝕄)
    (S : Set (Fin n → 𝕄)) (W : Set 𝕄) (f : ℕ → R) (N : ℕ) : Prop :=
  ∀ (Δ : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))) (U : Set 𝕄), U.Finite →
    ∃ c c' : ℕ → Fin m → 𝕄,
      (∃ a ∈ S, (φ (f 0)).Realize (Sum.elim a (d (f 0))) ∧
        ∀ i < N, (φ (f (i + 1))).Realize (Sum.elim a (c i))) ∧
      ∀ i < N, range (c i) ⊆ W ∧ range (c' i) ⊆ W ∧ L.ConjOver M (d (f (i + 1))) (c' i) ∧
        L.KimIndepModel M (range (c' i)) (entries c' (Ioo i N)) ∧
        AgreeOn Δ (U ∪ range (d (f 0)) ∪ entries c (Iio i) ∪ entries c' (Iio i)) (c i) (c' i)

/-- The induction step. Let `ρ₀, ρ₁, …` be automorphisms over `M ∪ Y` such that the image of `d_l`
under `ρ_j'` for `l = f 0` is Kim-independent over `M` from the image of `W` under `ρ_j` for all
`j < j'`. The new set consists of the images of `W` and of `d_l` under all these automorphisms, and
the new array starts with two images of `d_l`. -/
private theorem HasJointArray.succ [Finite R]
    (hcover : ∀ a ∈ S, ∃ l, (φ l).Realize (Sum.elim a (d l)))
    (hS : ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ Y) → ∀ a ∈ S, σ ∘ a ∈ S)
    (h : HasJointArray M φ d S W f N) {ρ : ℕ → 𝕄 ≃[L] 𝕄} (hρ : ∀ j, (ρ j).Fixes (M ∪ Y))
    (hρi : ∀ j j', j < j' → L.KimIndepModel M (range (ρ j' ∘ d (f 0))) (ρ j '' W)) :
    ∃ l, HasJointArray M φ d S (⋃ j, (ρ j '' W ∪ range (ρ j ∘ d (f 0))))
      (fun i => i.casesOn l f) (N + 1) := by
  classical
  have := Fintype.ofFinite R
  -- if no `l` works for all finite sets, then no `l` works for the union of finitely many of them
  by_contra! H
  simp only [HasJointArray, not_forall] at H
  choose Δ U hU H using H
  let Δ' := Finset.univ.biUnion Δ
  let U' : Set 𝕄 := ⋃ l, (U l ∪ range (d l))
  have hU' : U'.Finite := finite_iUnion fun l => (hU l).union (finite_range _)
  -- two of the images of `d_l` for `l = f 0` agree; we use the old array in the image of `W`
  obtain ⟨j, j', hj, hagree⟩ := exists_lt_agreeOn Δ' hU' fun j => ρ j ∘ d (f 0)
  have hρM (j : ℕ) : (ρ j).Fixes M := (hρ j).mono subset_union_left
  obtain ⟨c, c', ⟨a, haS, ha₀, ha⟩, hc⟩ := h Δ' ((ρ j).symm '' (U' ∪ range (ρ j' ∘ d (f 0))))
    ((hU'.union (finite_range _)).image _)
  obtain ⟨l, hl⟩ := hcover _ (hS (ρ j) (hρ j) a haS)
  let e : ℕ → Fin m → 𝕄 := fun i => i.casesOn (ρ j ∘ d (f 0)) fun i => ρ j ∘ c i
  let e' : ℕ → Fin m → 𝕄 := fun i => i.casesOn (ρ j' ∘ d (f 0)) fun i => ρ j ∘ c' i
  have hW {t : Fin m → 𝕄} (ht : range t ⊆ W) : range (ρ j ∘ t) ⊆ ρ j '' W := by
    rw [range_comp]
    exact image_mono ht
  have hsub (i : ℕ) : ρ i '' W ∪ range (ρ i ∘ d (f 0)) ⊆
      ⋃ j, (ρ j '' W ∪ range (ρ j ∘ d (f 0))) := subset_iUnion_of_subset i Subset.rfl
  have hreal {q : R} {t : Fin m → 𝕄} (ht : (φ q).Realize (Sum.elim a t)) :
      (φ q).Realize (Sum.elim (ρ j ∘ a) (ρ j ∘ t)) := by
    rw [← Sum.comp_elim]
    exact ((ρ j).sameType _ _).1 ht
  refine H l ⟨e, e', ⟨ρ j ∘ a, hS (ρ j) (hρ j) a haS, hl, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rcases i with _ | i
    · exact hreal ha₀
    · exact hreal (ha i (Nat.lt_of_succ_lt_succ hi))
  rcases i with _ | i
  · -- the new pair
    refine ⟨subset_union_right.trans (hsub j), subset_union_right.trans (hsub j'),
      ⟨ρ j', hρM j', rfl⟩, (hρi j j' hj).mono_right ?_, ?_⟩
    · rintro _ ⟨i, ⟨hi₀, hi⟩, k, rfl⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
      exact hW (hc i (Nat.lt_of_succ_lt_succ hi)).2.1 ⟨k, rfl⟩
    · refine hagree.mono (Finset.subset_biUnion_of_mem Δ (Finset.mem_univ l)) ?_
      rintro x (((hx | hx) | ⟨i, hi, -⟩) | ⟨i, hi, -⟩)
      exacts [mem_iUnion.2 ⟨l, .inl hx⟩, mem_iUnion.2 ⟨l, .inr hx⟩, absurd hi (Nat.not_lt_zero i),
        absurd hi (Nat.not_lt_zero i)]
  · -- the pairs of the old array
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hc i (Nat.lt_of_succ_lt_succ hi)
    refine ⟨((hW h₁).trans subset_union_left).trans (hsub j),
      ((hW h₂).trans subset_union_left).trans (hsub j), h₃.trans ⟨ρ j, hρM j, rfl⟩, ?_,
      (h₅.image (ρ j)).mono (Finset.subset_biUnion_of_mem Δ (Finset.mem_univ l)) ?_⟩
    · have := h₄.image_of_fixes kimSmall_isInvariant (hρM j)
      rw [← range_comp] at this
      refine this.mono_right ?_
      rintro _ ⟨i', ⟨hi₁, hi₂⟩, k, rfl⟩
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi₁)
      exact ⟨_, ⟨i', ⟨by omega, by omega⟩, k, rfl⟩, rfl⟩
    · rw [image_union, image_union, image_union, Equiv.image_symm_image]
      rintro x (((hx | hx) | ⟨i', hi', k, rfl⟩) | ⟨i', hi', k, rfl⟩)
      · exact .inl (.inl (.inl (.inl (mem_iUnion.2 ⟨l, .inl hx⟩))))
      · exact .inl (.inl (.inl (.inl (mem_iUnion.2 ⟨l, .inr hx⟩))))
      · rcases i' with _ | i'
        · exact .inl (.inl (.inr ⟨_, ⟨k, rfl⟩, rfl⟩))
        · exact .inl (.inr ⟨_, ⟨i', Nat.lt_of_succ_lt_succ hi', k, rfl⟩, rfl⟩)
      · rcases i' with _ | i'
        · exact .inl (.inl (.inl (.inr ⟨k, rfl⟩)))
        · exact .inr ⟨_, ⟨i', Nat.lt_of_succ_lt_succ hi', k, rfl⟩, rfl⟩

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄] [IsModelSet L M]
  [SmallerThan κ M] [SmallerThan κ Y]

include κ

/-- The construction of the arrays. -/
private theorem exists_hasJointArray [Finite R]
    (hcover : ∀ a ∈ S, ∃ l, (φ l).Realize (Sum.elim a (d l)))
    (hS : ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ Y) → ∀ a ∈ S, σ ∘ a ∈ S) (hS₀ : S.Nonempty)
    (hY : ∀ l, L.KimIndepModel M Y (range (d l))) (N : ℕ) :
    ∃ (W : Set 𝕄) (f : ℕ → R), SmallerThan κ W ∧ HasJointArray M φ d S W f N := by
  induction N with
  | zero =>
    obtain ⟨a, ha⟩ := hS₀
    obtain ⟨l, hl⟩ := hcover a ha
    exact ⟨∅, fun _ => l, inferInstance, fun Δ U _ => ⟨fun _ => d l, fun _ => d l,
      ⟨a, ha, hl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  | succ N ih =>
    obtain ⟨W, f, hW, h⟩ := ih
    -- by extension there is a suitable automorphism for each small set `Z`
    have step (Z : {Z : Set 𝕄 // SmallerThan κ Z}) : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ Y) ∧
        L.KimIndepModel M (range (σ ∘ d (f 0))) Z.1 := by
      have := Z.2
      obtain ⟨σ, hσ, hσi⟩ := (hY (f 0)).symm.exists_fixes (kimSmall_isIdealAt M) Z.1
      exact ⟨σ, hσ, by rw [range_comp]; exact hσi.mono_right subset_union_right⟩
    choose τ hτ hτi using step
    -- we apply it to the union of the earlier images of `W`
    let Z : ℕ → {Z : Set 𝕄 // SmallerThan κ Z} := fun j =>
      j.rec ⟨∅, inferInstance⟩ fun _ Z => ⟨Z.1 ∪ τ Z '' W, have := Z.2; inferInstance⟩
    have hZ : Monotone fun j => (Z j).1 := monotone_nat_of_le_succ fun j => subset_union_left
    obtain ⟨l, hl⟩ := h.succ hcover hS (ρ := fun j => τ (Z j)) (fun j => hτ _) fun j j' hj =>
      (hτi (Z j')).mono_right ((subset_union_right : τ (Z j) '' W ⊆ (Z (j + 1)).1).trans (hZ hj))
    exact ⟨_, _, inferInstance, hl⟩

/-- Let `Y` be Kim-independent over the model `M` from each of the finitely many tuples `d_l`, and
let `φ_l(x; d_l)` be a formula that Kim-divides over `M`, for each `l`. Let `S` be a set of tuples
that is mapped to itself by all automorphisms over `M ∪ Y`, for example the set of all solutions of
a formula over `M ∪ Y`. If each element of `S` satisfies one of the formulas `φ_l(x; d_l)`, then `S`
is empty. -/
theorem KimIndepModel.eq_empty_of_forall_exists_realize [Finite R]
    (hcover : ∀ a ∈ S, ∃ l, (φ l).Realize (Sum.elim a (d l)))
    (hS : ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ Y) → ∀ a ∈ S, σ ∘ a ∈ S)
    (hY : ∀ l, L.KimIndepModel M Y (range (d l))) (hφ : ∀ l, kimSmall L 𝕄 M (φ l) (d l)) :
    S = ∅ := by
  classical
  have := Fintype.ofFinite R
  by_contra hS₀
  choose k hk using fun l => (hφ l).exists_card
  choose N Δ hN using fun l => exists_not_kArray_of_agreeOn (𝕄 := 𝕄) (φ l) (k l)
  obtain ⟨W, f, -, h⟩ := exists_hasJointArray hcover hS (ne_empty_iff_nonempty.1 hS₀) hY
    (∑ l, N l + 1)
  obtain ⟨c, c', ⟨a, -, -, ha⟩, hc⟩ := h (Finset.univ.biUnion Δ) ∅ finite_empty
  -- some `l` occurs often enough
  obtain ⟨l, hl⟩ : ∃ l, N l ≤ {i ∈ Finset.range (∑ l, N l + 1) | f (i + 1) = l}.card := by
    by_contra! H
    have h₁ := Finset.card_eq_sum_card_fiberwise (f := fun i => f (i + 1))
      (s := Finset.range (∑ l, N l + 1)) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    have h₂ := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (H l).le
    rw [Finset.card_range] at h₁
    omega
  -- we take only the pairs for this `l`
  let g (i : ℕ) : ℕ := if hi : i < N l then Finset.orderEmbOfCardLe _ hl ⟨i, hi⟩ else 0
  have hgN (i : ℕ) (hi : i < N l) : g i < ∑ l, N l + 1 ∧ f (g i + 1) = l := by
    have := Finset.orderEmbOfCardLe_mem _ hl ⟨i, hi⟩
    simp only [g, dite_eq_left hi]
    simpa using this
  have hg {i j : ℕ} (hij : i < j) (hj : j < N l) : g i < g j := by
    simp only [g, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact (Finset.orderEmbOfCardLe _ hl).strictMono hij
  obtain ⟨g', hg'N, hg', a', ha'⟩ := hN l (fun i => c (g i)) (fun i => c' (g i)) (fun i hi => by
    refine (hc _ (hgN i hi).1).2.2.2.2.mono (Finset.subset_biUnion_of_mem Δ (Finset.mem_univ l)) ?_
    rintro _ (⟨j, hj, x, rfl⟩ | ⟨j, hj, x, rfl⟩)
    exacts [.inl (.inr ⟨g j, hg hj hi, x, rfl⟩), .inr ⟨g j, hg hj hi, x, rfl⟩])
    ⟨a, fun i hi => by have := ha _ (hgN i hi).1; rwa [(hgN i hi).2] at this⟩
  -- in the reverse order the tuples `c'ᵢ` are as in the choice of `k l`
  refine hk l (fun i => c' (g (g' i))) (fun i hi => ?_) (fun i hi => ?_) ⟨a', ha'⟩
  · have := (hc _ (hgN _ (hg'N i hi)).1).2.2.1
    rwa [(hgN _ (hg'N i hi)).2] at this
  · refine (hc _ (hgN _ (hg'N i hi)).1).2.2.2.1.mono_right ?_
    rintro _ ⟨j, hj, x, rfl⟩
    exact ⟨g (g' j), ⟨hg (hg' j i hj hi) (hg'N j (lt_trans hj hi)),
      (hgN _ (hg'N j (lt_trans hj hi))).1⟩, x, rfl⟩

/-! ### Joint extension -/

/-- The formula `φ(x; b)` implies a disjunction of finitely many formulas that Kim-divide over `C`,
such that the parameters of each of them belong to the union of `C` and one of the sets `D i`. -/
private def jointSmall {ι : Type u₁} (D : ι → Set 𝕄) : SmallnessNotion L 𝕄 := fun C n _ φ b =>
  ∃ (Q : Type) (_ : Finite Q) (N K : Q → ℕ) (ψ : ∀ l, L.Formula (Fin (N l) ⊕ Fin (K l)))
    (f : ∀ l, Fin (N l) → Fin n) (d : ∀ l, Fin (K l) → 𝕄),
      (∀ l, kimSmall L 𝕄 C (ψ l) (d l) ∧ ∃ i, ∀ j, d l j ∈ C ∪ D i) ∧
        ∀ a, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim (a ∘ f l) (d l))

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄] [IsModelSet L M]
  [SmallerThan κ M] [SmallerThan κ Y] in
private theorem jointSmall_isIdealAt {ι : Type u₁} (D : ι → Set 𝕄) (C : Set 𝕄) :
    (jointSmall (L := L) D).IsIdealAt C := by
  intro n m φ b r N K ψ f d hψ h
  choose Q hQ N' K' ψ' f' d' hψ' h' using hψ
  refine ⟨Σ l, Q l, inferInstance, fun x => N' x.1 x.2, fun x => K' x.1 x.2, fun x => ψ' x.1 x.2,
    fun x => f x.1 ∘ f' x.1 x.2, fun x => d' x.1 x.2, fun x => hψ' x.1 x.2, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := h a ha
  obtain ⟨x, hx⟩ := h' l _ hl
  exact ⟨⟨l, x⟩, hx⟩

/-- **Joint extension** over a model `M`. Suppose that `Y` is Kim-independent over `M` from each of
the sets `D i`. Then each small set `W` has a copy `W'` over `M ∪ Y` such that `Y ∪ W'` is
Kim-independent over `M` from each of the sets `D i`. -/
theorem KimIndepModel.exists_fixes_forall {ι : Type u₁} [SmallerThan κ ι] {D : ι → Set 𝕄}
    [∀ i, SmallerThan κ (D i)] (hY : ∀ i, L.KimIndepModel M Y (D i)) (W : Set 𝕄)
    [SmallerThan κ W] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ Y) ∧ ∀ i, L.KimIndepModel M (Y ∪ σ '' W) (D i) := by
  obtain h𝕄 | h𝕄 := isEmpty_or_nonempty 𝕄
  · exact ⟨.refl L 𝕄, .refl _, fun i => by
      rw [eq_empty_of_isEmpty (D i)]
      exact kimIndepModel_empty M _⟩
  suffices H : ∀ ⦃n m : ℕ⦄ (θ : L.Formula (Fin n ⊕ Fin m)) (a : Fin n → 𝕄) (e : Fin m → 𝕄),
      (∀ i, a i ∈ Y ∪ W) → (∀ i, e i ∈ M ∪ Y) → θ.Realize (Sum.elim a e) →
        ¬ jointSmall D M θ e by
    obtain ⟨σ, hσ, hi⟩ := (jointSmall_isIdealAt D M).exists_fixes H (⋃ i, D i)
    refine ⟨σ, hσ, fun i n m φ a b ha hb hφ hsmall => ?_⟩
    rw [← hσ.image_eq_of_subset subset_union_right, ← image_union] at ha
    refine hi φ a b ha (fun j => ?_) hφ ⟨Unit, inferInstance, fun _ => n, fun _ => m, fun _ => φ,
      fun _ => id, fun _ => b, fun _ => ⟨hsmall, i, hb⟩, fun a ha => ⟨(), ha⟩⟩
    exact (hb j).imp id fun h => .inr (mem_iUnion.2 ⟨i, h⟩)
  -- the formula `θ(x; e)` cannot imply a disjunction as in the definition of `jointSmall`; we first
  -- extend all tuples of parameters to the same length
  rintro n m θ a e - he hθ ⟨Q, hQ, N, K, ψ, f, d, hψ, hcover⟩
  obtain ⟨x₀, hx₀⟩ := IsModelSet.nonempty (L := L) (M := M)
  obtain ⟨m', hm'⟩ := Finite.exists_le K
  let d' (l : Q) : Fin m' → 𝕄 := fun i => if h : i.1 < K l then d l ⟨i, h⟩ else x₀
  let ψ' (l : Q) : L.Formula (Fin n ⊕ Fin m') :=
    (ψ l).relabel (Sum.map (f l) (Fin.castLE (hm' l)))
  have hψ' (l : Q) (a : Fin n → 𝕄) : (ψ' l).Realize (Sum.elim a (d' l)) ↔
      (ψ l).Realize (Sum.elim (a ∘ f l) (d l)) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map,
      show d' l ∘ Fin.castLE (hm' l) = d l from funext fun i => dite_eq_left i.2]
  have hempty := KimIndepModel.eq_empty_of_forall_exists_realize (M := M) (Y := Y)
    (S := {a | θ.Realize (Sum.elim a e)}) (φ := ψ') (d := d')
    (fun a ha => (hcover a ha).imp fun l => (hψ' l a).2)
    (fun σ hσ a ha => by
      have := (σ.sameType _ θ).1 ha
      rwa [Sum.comp_elim, hσ.comp_eq he] at this)
    (fun l => by
      obtain ⟨i, hi⟩ := (hψ l).2
      refine (hY i).mono Subset.rfl (range_subset_iff.2 fun j => ?_)
      by_cases h : j.1 < K l
      · simpa only [d', dite_eq_left h] using hi ⟨j, h⟩
      · simpa only [d', dite_eq_right h] using .inl hx₀)
    (fun l => kimSmall_isIdealAt M (ψ' l) (d' l) 1 (fun _ => N l) (fun _ => K l) (fun _ => ψ l)
      (fun _ => f l) (fun _ => d l) (fun _ => (hψ l).1) fun a ha => ⟨0, (hψ' l a).1 ha⟩)
  exact (hempty ▸ hθ : a ∈ (∅ : Set (Fin n → 𝕄)))

/-- Let `Y` be Kim-independent over the model `M` from each of the sets `A`, `B` and `C`. Then
`M ∪ Y` is contained in a small model that is Kim-independent over `M` from each of these sets. -/
theorem KimIndepModel.exists_isModelSet_three {A B C : Set 𝕄} [SmallerThan κ A] [SmallerThan κ B]
    [SmallerThan κ C] (hA : L.KimIndepModel M Y A) (hB : L.KimIndepModel M Y B)
    (hC : L.KimIndepModel M Y C) : ∃ N : Set 𝕄, IsModelSet L N ∧ SmallerThan κ N ∧ M ∪ Y ⊆ N ∧
      L.KimIndepModel M N A ∧ L.KimIndepModel M N B ∧ L.KimIndepModel M N C := by
  obtain ⟨N, _, _, hN⟩ := exists_isModelSet_superset (L := L) (M ∪ Y)
  have (i : Fin 3) : SmallerThan κ (![A, B, C] i) := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, h⟩ := KimIndepModel.exists_fixes_forall (M := M) (Y := Y) (D := ![A, B, C])
    (fun i => by fin_cases i <;> assumption) N
  refine ⟨σ '' N, inferInstance, inferInstance, ?_, (h 0).mono_left subset_union_right,
    (h 1).mono_left subset_union_right, (h 2).mono_left subset_union_right⟩
  rw [← hσ.image_eq]
  exact image_mono hN

end FirstOrder.Language
