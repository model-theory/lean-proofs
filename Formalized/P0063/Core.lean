module

public import Formalized.P0063.Array
public import Formalized.Common.NSOP1.Arrays
public import Formalized.Common.NSOP1.KimModel
import Formalized.Common.NSOP1.JointExtension
import Formalized.Common.NSOP1.TwoModels
import Formalized.Common.Simple.Sequences
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-!
# The theorem in a large monster model

Let `𝕄` be a monster model in which no formula has the property SOP₁, and let `A ⊆ M` be small sets
such that `M` is a model. Let `φ l (x; b l)` be finitely many formulas that Kim-divide over `A`.
Under the assumption that there is a small well-ordered set that is longer than the number of types
over `M`, we show that for each tuple `a` there is a copy of `b` over `A` such that none of the
formulas is true for `a` and this copy (`P0063.exists_fixes_forall_not_realize`).

Otherwise we take the array of `Formalized.P0063.Array`, where the property `G l` of a tuple `y` is
that `φ l (a; y)` is true. By the pigeonhole principle there are infinitely many rows with the same
`l` such that their second members have the same type over `M`. We number these rows by `0, 1, …`.
Let `eᵢ` be the first member and `dᵢ` the second member of the row number `i`.

* All members of a row except the first one have the type of `d₀` over `M`, and each of them is
  independent over `M` from the earlier ones. The row is a copy of a sequence for which the formulas
  `φ l (x; ·)` have no common solution. By Kim's lemma over models, `φ l (x; d₀)` Kim-divides over
  `M`.
* The formulas `φ l (x; eᵢ)` have the common solution `a`. Each row is indiscernible over the later
  ones, and so `eᵢ` and `dᵢ` have the same type over all `eⱼ` and `dⱼ` with `j > i`. In an NSOP₁
  theory this implies that arbitrarily many of the formulas `φ l (x; dᵢ)` have a common solution.
* But the tuples `dᵢ` have the same type over `M`, and each of them is independent over `M` from the
  earlier ones. So only a bounded number of the formulas `φ l (x; dᵢ)` can have a common solution.

The last step is `P0063.false_of_pairs`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0063

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄]

include κ

/-- The last step. Let `M` be a small model. There are no tuples `a` and `eᵢ`, `dᵢ` for all natural
numbers `i`, and a formula `φ(x; y)` with the following properties: `φ(a; eᵢ)` is true for all `i`;
the tuples `eᵢ` and `dᵢ` are conjugate over all `eⱼ` and `dⱼ` with `j > i`; the tuples `dᵢ` have the
same type over `M`, and each of them is Kim-independent over `M` from the earlier ones; and the
formula `φ(x; d₀)` Kim-divides over `M`. -/
theorem false_of_pairs {M : Set 𝕄} [IsModelSet L M] [SmallerThan κ M] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {a : Fin n → 𝕄} {e d : ℕ → Fin m → 𝕄}
    (ha : ∀ i, φ.Realize (Sum.elim a (e i)))
    (hed : ∀ i, L.ConjOver (entries e (Ioi i) ∪ entries d (Ioi i)) (e i) (d i))
    (hd : ∀ i, L.ConjOver M (d 0) (d i))
    (hdi : ∀ i, L.KimIndepModel M (range (d i)) (entries d (Iio i)))
    (hφ : kimSmall L 𝕄 M φ (d 0)) : False := by
  classical
  obtain ⟨k, hk⟩ := hφ.exists_card
  obtain ⟨N, hN⟩ := exists_not_kArray_of_conjOver (𝕄 := 𝕄) φ k
  -- in the reverse order, NSOP₁ gives `k` formulas `φ(x; dᵢ)` with a common solution
  obtain ⟨S, hS, hcard, a', ha'⟩ := hN (fun i => e (N - 1 - i)) (fun i => d (N - 1 - i))
    (fun i hi => (hed (N - 1 - i)).mono (by
      rw [entries_comp e, entries_comp d]
      have : (fun i => N - 1 - i) '' Iio i ⊆ Ioi (N - 1 - i) := by
        rintro _ ⟨j, hj, rfl⟩
        have : j < i := hj
        change N - 1 - i < N - 1 - j
        omega
      exact union_subset_union (entries_mono this) (entries_mono this)))
    ⟨a, fun i _ => ha _⟩
  -- we list them in the increasing order
  have hcard' : (S.image fun i => N - 1 - i).card = k := by
    rw [Finset.card_image_of_injOn, hcard]
    intro i hi j hj hij
    have := hS i hi
    have := hS j hj
    have : N - 1 - i = N - 1 - j := hij
    omega
  obtain ⟨g, hg, hgS⟩ := exists_strictMono_extend
    ((S.image fun i => N - 1 - i).orderEmbOfFin hcard').strictMono
  refine hk (fun i => d (g i)) (fun i _ => hd _) (fun i _ => (hdi (g i)).mono_right ?_)
    ⟨a', fun i hi => ?_⟩
  · rw [entries_comp]
    exact entries_mono (image_subset_iff.2 fun j hj => hg hj)
  · have h := Finset.orderEmbOfFin_mem (S.image fun i => N - 1 - i) hcard' ⟨i, hi⟩
    rw [← hgS ⟨i, hi⟩] at h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
    have := ha' j hj
    rwa [hji] at this

/-- **The theorem for large monster models.** Let `M` be a small model that contains the set `A`,
and suppose that there is a small well-ordered set `J` that is long for `M`. Let `φ l`, for `l` in
the finite set `R`, be formulas, and let `I l` be Morley sequences over `A` such that no tuple
satisfies all formulas `φ l (x; I l i)`. Then for each tuple `a` there is an automorphism `σ` over
`A` such that none of the formulas `φ l (a; σ (I l 0))` is true. -/
theorem exists_fixes_forall_not_realize {A M : Set 𝕄} [SmallerThan κ A] [SmallerThan κ M]
    [IsModelSet L M] (hAM : A ⊆ M) {J : Type u₁} [LinearOrder J] [WellFoundedLT J] [SmallerThan κ J]
    (hJ : IsLong L M ℕ J) {R : Type u₂} [Finite R] {n : ℕ} {K : R → ℕ}
    {φ : ∀ l, L.Formula (Fin n ⊕ Fin (K l))} {I : ∀ l, ℕ → Fin (K l) → 𝕄}
    (hI : ∀ l, L.IsMorleySequenceOver A (I l))
    (hφ : ∀ l, ¬ ∃ a, ∀ i, (φ l).Realize (Sum.elim a (I l i))) (a : Fin n → 𝕄) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ l, ¬ (φ l).Realize (Sum.elim a (σ ∘ I l 0)) := by
  classical
  by_contra! hH
  -- we may leave out the formulas whose tuple of parameters is empty
  let R' : Type u₂ := {l : R // 0 < K l}
  have hR' (σ : 𝕄 ≃[L] 𝕄) (hσ : σ.Fixes A) :
      ∃ l : R', (φ l).Realize (Sum.elim a (σ ∘ I l 0)) := by
    obtain ⟨l, hl⟩ := hH σ hσ
    refine ⟨⟨l, Nat.pos_of_ne_zero fun h0 => hφ l ⟨a, fun i => ?_⟩⟩, hl⟩
    have : IsEmpty (Fin (K l)) := by rw [h0]; infer_instance
    rwa [Subsingleton.elim (I l i) (σ ∘ I l 0)]
  -- all tuples of parameters are extended to sequences
  let g (l : R') (k : ℕ) : Fin (K l) := ⟨k % K l, Nat.mod_lt _ l.2⟩
  have hg (l : R') : g l ∘ Fin.val = id := funext fun k => Fin.ext (Nat.mod_eq_of_lt k.2)
  have hcomp (l : R') (i : ℕ) : (fun k => I l i (g l k)) ∘ Fin.val = I l i := by
    change I l i ∘ (g l ∘ Fin.val) = I l i
    rw [hg, Function.comp_id]
  obtain ⟨f, c, hc⟩ := exists_array (M := M) (R := R') hJ (fun l => (hI l).comp_right (g l))
    (G := fun l y => (φ l).Realize (Sum.elim a (y ∘ Fin.val))) fun σ hσ => by
      obtain ⟨l, hl⟩ := hR' σ hσ
      refine ⟨l, ?_⟩
      have : (σ ∘ fun k => I l 0 (g l k)) ∘ Fin.val = σ ∘ I l 0 := congrArg (σ ∘ ·) (hcomp l 0)
      exact this ▸ hl
  -- infinitely many rows have the same number and the same type over `M`
  obtain ⟨h, hh, hM⟩ := hJ fun α => row c α 1
  obtain ⟨l, hl⟩ := Finite.exists_infinite_fiber fun i => f (h i)
  have hinf : {i | f (h i) = l}.Infinite := infinite_coe_iff.1 hl
  let q : ℕ → J := fun i => h (Nat.nth (fun i => f (h i) = l) i)
  have hq : StrictMono q := hh.comp (Nat.nth_strictMono hinf)
  have hql (i : ℕ) : f (q i) = l := Nat.nth_mem_of_infinite hinf i
  have hqM (i j : ℕ) : L.ConjOver M (row c (q i) 1) (row c (q j) 1) := (hM _).symm.trans (hM _)
  have hfork {α : J} {i : ℕ} {B : Set 𝕄}
      (hB : B ⊆ entries c (Iio α) ∪ entries (row c α) (Iio (i + 1))) :
      L.KimIndepModel M (range (row c α (i + 1))) B := by
    have := (hc α).2.2.2.1 i
    rw [union_assoc] at this
    exact ForkIndep.kimIndepModel ((this.mono_base hAM (subset_union_left.trans
      subset_union_right)).mono_right (hB.trans subset_union_right))
  refine false_of_pairs (M := M) (φ := φ l) (a := a) (e := fun i => row c (q i) 0 ∘ Fin.val)
    (d := fun i => row c (q i) 1 ∘ Fin.val) (fun i => ?_) (fun i => ?_)
    (fun i => (hqM 0 i).comp _) (fun i => ?_) ?_
  · have := (hc (q i)).1
    rwa [hql i] at this
  · refine (((hc (q i)).2.2.2.2.conjOver 0 1).comp Fin.val).mono ?_
    refine (union_subset ?_ ?_).trans subset_union_right <;>
    · rintro _ ⟨j, hj, k, rfl⟩
      exact apply_mem_entries (a := c) (show q j ∈ Ioi (q i) from hq hj) _
  · refine (hfork (i := 0) (subset_union_left.trans' ?_)).mono_left (range_comp_subset_range _ _)
    rintro _ ⟨j, hj, k, rfl⟩
    exact apply_mem_entries (a := c) (show q j ∈ Iio (q i) from hq hj) _
  · -- the first of these rows shows that `φ l` Kim-divides over `M`
    refine (kimSmall_iff_of_kimIndepModel_entries
      (z := fun j => row c (q 0) (j + 1) ∘ Fin.val) (fun j => ((hc (q 0)).2.2.1 j).comp _)
      fun j => ?_).2 ?_
    · refine (hfork (subset_union_right.trans' ?_)).mono_left (range_comp_subset_range _ _)
      rintro _ ⟨i, hi, k, rfl⟩
      exact apply_mem_entries (a := row c (q 0))
        (show i + 1 ∈ Iio (j + 1) from Nat.succ_lt_succ hi) _
    · rintro ⟨a', ha'⟩
      have := (hc (q 0)).2.1
      rw [hql 0] at this
      obtain ⟨σ, -, hσ⟩ := this
      obtain ⟨τ, -, hτ⟩ := (hI l).1.exists_fixes (e := fun i : ℕ => i) (e' := fun i => i + 1)
        (by simp)
      refine hφ l ⟨τ.symm ∘ σ.symm ∘ a', fun i => ?_⟩
      rw [Equiv.realize_sumElim_symm, hτ, Equiv.realize_sumElim_symm, ← hcomp l (i + 1)]
      have := ha' i
      rwa [← hσ] at this

end P0063
