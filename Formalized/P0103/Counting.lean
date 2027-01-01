module

public import Formalized.P0103.Defs
import Formalized.P0046.OneVariable
import Formalized.P0103.Converse
import Formalized.P0103.Ramsey
import Formalized.P0103.Strong
import Formalized.P0103.TwoInconsistent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Ramsey.Simultaneous

/-!
# The number of partial types over finite sets

Let `φ(x; y)` be a formula and `A` a finite set of parameters. We consider consistent sets that
consist of at most `k` formulas `φ(x; a)` with `a ∈ A`. Two such sets are *`1`-inconsistent* if
there are formulas `φ(x; a)` in the first set and `φ(x; a')` in the second set that have no common
solution. A. Chernikov and C. Jiang (*Fractional Helly property and combinatorics of forking in NTP₂
theories*, 2026, arXiv:2605.18123v1, Definition 9.18) consider the largest size `f(k, ℓ)` of a
family of such sets that are pairwise `1`-inconsistent, where `A` ranges over all sets with `ℓ`
elements and `1 ≤ k ≤ ℓ`. Here `k` is arbitrary and `ℓ ≥ 1`. For polynomial bounds this makes no
difference, because a set with fewer than `k` elements has fewer than `2 ^ k` subsets. The case
`ℓ = 0` has to be left out, because the family that consists of the empty set has one member.

* `FirstOrder.Language.Formula.IsInconsistentFamily`: the families.
* `FirstOrder.Language.Theory.HasPolynomialBound`: there is a number `d` such that for every `k` the
  function `f(k, ·)` is bounded by a constant multiple of `ℓ ^ d`. The number `d` does not depend on
  `k`.
* `FirstOrder.Language.Theory.IsNTP2.hasPolynomialBound`,
  `FirstOrder.Language.Theory.isNTP2_of_forall_hasPolynomialBound`: a complete theory is NTP₂ if and
  only if all formulas in finitely many variables have this property.
-/

@[expose] public section

universe u v w u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The members of the family `Q` are subsets of `A` with at most `k` elements. For every `q ∈ Q`
the formulas `φ(x; b)`, for `b ∈ q`, have a common solution, and any two different members of `Q`
are `1`-inconsistent: there are `b` in the first one and `b'` in the second one such that `φ(x; b)`
and `φ(x; b')` have no common solution. -/
structure Formula.IsInconsistentFamily (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M] (k : ℕ)
    (A : Finset (β → M)) (Q : Finset (Finset (β → M))) : Prop where
  subset : ∀ q ∈ Q, q ⊆ A
  card_le : ∀ q ∈ Q, q.card ≤ k
  consistent : ∀ q ∈ Q, ∃ x : α → M, ∀ b ∈ q, φ.Realize (Sum.elim x b)
  inconsistent : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ b ∈ q, ∃ b' ∈ q',
    ¬ ∃ x : α → M, φ.Realize (Sum.elim x b) ∧ φ.Realize (Sum.elim x b')

/-- There is a number `d` such that for every `k` the size of the families of pairwise
`1`-inconsistent consistent sets of at most `k` formulas `φ(x; a)`, where `a` belongs to a set with
`ℓ ≥ 1` elements in a model of `T`, is bounded by `c ℓ ^ d`. Here `c` may depend on `k`, but `d`
does not. -/
def Theory.HasPolynomialBound (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ d : ℕ, ∀ k : ℕ, ∃ c : ℕ, ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
    (A : Finset (β → M)) (Q : Finset (Finset (β → M))), A.Nonempty →
      φ.IsInconsistentFamily k A Q → Q.card ≤ c * A.card ^ d

variable {T : L.Theory}

/-- A nonempty finite set with at most `k` elements is the range of a tuple of length `k`. -/
theorem exists_range_eq {X : Type*} {E : Finset X} (hE : E.Nonempty) {k : ℕ} (h : E.card ≤ k) :
    ∃ z : Fin k → X, range z = E := by
  obtain ⟨x₀, hx₀⟩ := hE
  refine ⟨fun i => if hi : (i : ℕ) < E.card then (E.equivFin.symm ⟨i, hi⟩).1 else x₀, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    dsimp only
    split_ifs with hi
    exacts [(E.equivFin.symm ⟨i, hi⟩).2, hx₀]
  · intro hx
    have hx' := (E.equivFin ⟨x, hx⟩).2
    exact ⟨⟨E.equivFin ⟨x, hx⟩, hx'.trans_le h⟩, by simp [hx']⟩

/-- A set with `N` elements has at most `(N + 1) ^ n` subsets with at most `n` elements. -/
theorem card_filter_powerset_le {X : Type*} [DecidableEq X] (B : Finset X) (n : ℕ) :
    (B.powerset.filter fun C => C.card ≤ n).card ≤ (B.card + 1) ^ n := by
  -- every such subset is the set of the values of a function on `n` elements
  have h : (B.powerset.filter fun C => C.card ≤ n) ⊆
      (Finset.univ : Finset (Fin n → Option B)).image fun f =>
        B.attach.filter (fun x => ∃ i, f i = some x) |>.image Subtype.val := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    refine Finset.mem_image.2 ⟨fun i => if hi : (i : ℕ) < C.card then
      some ⟨(C.equivFin.symm ⟨i, hi⟩).1, hC.1 (C.equivFin.symm ⟨i, hi⟩).2⟩ else none,
      Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hx, i, hi⟩
      split_ifs at hi with h
      rw [Option.some_inj, Subtype.mk.injEq] at hi
      exact hi ▸ (C.equivFin.symm ⟨i, h⟩).2
    · intro hx
      have hx' := (C.equivFin ⟨x, hx⟩).2
      exact ⟨hC.1 hx, ⟨C.equivFin ⟨x, hx⟩, hx'.trans_le hC.2⟩, by simp [hx']⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

/-- **NTP₂ theories have polynomial bounds.** For the proof let `ψ(x; y, y')` be the formula
`φ(x; y) ∧ φ(x; y')`. We assign to every member `q` of the family a small set `C` of pairs from `A`
as in the definition of ULCFS for `ψ`. If many members have the same set `C`, then Ramsey's theorem
gives a sequence of pairs that shows that a formula `ψ(x; b, b')` in the type of `q` divides over
`C`. So the number of the members of the family is bounded by a constant multiple of the number of
the sets `C`. -/
theorem Theory.IsNTP2.hasPolynomialBound (hT : T.IsNTP2) (hc : T.IsComplete) {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) : T.HasPolynomialBound φ := by
  classical
  -- the formula `φ(x; y) ∧ φ(x; y')`
  let ψ : L.Formula (Fin n ⊕ Fin (2 * m)) :=
    (φ.conjCopies (Fin 2)).relabel (Sum.map id finProdFinEquiv)
  let pair {M : Type (max u v)} (b b' : Fin m → M) (l : Fin (2 * m)) : M :=
    if (finProdFinEquiv.symm l).1 = 0 then b (finProdFinEquiv.symm l).2
      else b' (finProdFinEquiv.symm l).2
  have hψ {M : Type (max u v)} [L.Structure M] (x : Fin n → M) (b b' : Fin m → M) :
      ψ.Realize (Sum.elim x (pair b b')) ↔
        φ.Realize (Sum.elim x b) ∧ φ.Realize (Sum.elim x b') := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Formula.realize_conjCopies,
      Fin.forall_fin_two]
    simp only [pair, Function.comp_apply, _root_.Equiv.symm_apply_apply, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
  obtain ⟨Δ, n₁, -, H₁⟩ := (hT.hasStrongULCFSFor hc ψ 2).hasULCFSFor
  -- we may assume that the bound `n₀` is at least `2`
  let n₀ := n₁ + 2
  refine ⟨2 * n₀, fun k => ?_⟩
  obtain ⟨R₁, hR₁⟩ := exists_forall_exists_isIndiscernibleFor.{u, v, max u v} Δ (n₀ * (2 * m)) n₀
  obtain ⟨R₂, -, hR₂⟩ := Fin.exists_orderEmbedding_simultaneous_ramsey 2 R₁
    fun _ => Fin k → Fin k → Prop
  refine ⟨(R₂ + 2) * 2 ^ n₀, fun M _ _ _ A Q hA hQ => ?_⟩
  -- the pairs of elements of `A`, and the small sets of pairs that belong to the members of `Q`
  let B : Finset (Fin (2 * m) → M) := (A ×ˢ A).image fun p => pair p.1 p.2
  have hB {b b'} (hb : b ∈ A) (hb' : b' ∈ A) : pair b b' ∈ B :=
    Finset.mem_image_of_mem (fun p : (Fin m → M) × (Fin m → M) => pair p.1 p.2)
      (Finset.mk_mem_product hb hb')
  choose x hx using hQ.consistent
  have hC (q : Q) : ∃ C ⊆ B, C.card ≤ n₀ ∧ ∀ b ∈ B, ψ.Realize (Sum.elim (x q.1 q.2) b) →
      ¬ ψ.DividesInside Δ n₀ 2 b (tupleEntries (C : Set (Fin (2 * m) → M))) B := by
    obtain ⟨C, hCB, hC, h⟩ := H₁ M B (x q.1 q.2)
    exact ⟨C, hCB, hC.trans (Nat.le_add_right _ _), fun b hb hφ hd =>
      h b hb hφ (hd.mono Finset.Subset.rfl (Nat.le_add_right _ _) Subset.rfl Subset.rfl)⟩
  choose C hCB hCn hCdiv using hC
  -- few members have the same set
  have hfib (D : Finset (Fin (2 * m) → M)) (hD : D ∈ B.powerset.filter fun C => C.card ≤ n₀) :
      (Q.attach.filter fun q => C q = D).card ≤ R₂ + 2 := by
    by_contra! hcard
    have hDn := (Finset.mem_filter.1 hD).2
    -- many different members `g i` with the set `D`, as the ranges of tuples `a i` of length `k`
    obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (R₂ + 2))
      (s := Q.attach.filter fun q => C q = D) (by simpa using hcard.le)
    have hgD (i) : C (g i) = D := (Finset.mem_filter.1 (hg ⟨i, rfl⟩)).2
    have hinc {i j} (hij : i ≠ j) := hQ.inconsistent _ (g i).2 _ (g j).2
      fun h => hij (g.injective (Subtype.ext h))
    have hne (i) : (g i).1.Nonempty := by
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨b, hb, -⟩ := hinc hj.symm
      exact ⟨b, hb⟩
    choose a ha using fun i => exists_range_eq (hne i) (hQ.card_le _ (g i).2)
    have hag (i) (s : Fin k) : a i s ∈ (g i).1 :=
      Finset.mem_coe.1 (ha i ▸ mem_range_self s)
    have haA (i) (s : Fin k) : a i s ∈ A := hQ.subset _ (g i).2 (hag i s)
    -- by Ramsey's theorem we may assume that the positions of the inconsistent formulas are the
    -- same for all pairs of members
    let Inc (b b' : Fin m → M) : Prop :=
      ¬ ∃ x : Fin n → M, φ.Realize (Sum.elim x b) ∧ φ.Realize (Sum.elim x b')
    let ι : Fin R₂ ↪o Fin (R₂ + 2) := Fin.castLEOrderEmb (Nat.le_add_right _ _)
    obtain ⟨e₁, he₁⟩ := hR₂ fun j f s t => ∃ h : j = 2,
      Inc (a (ι (f (Fin.cast h.symm 0))) s) (a (ι (f (Fin.cast h.symm 1))) t)
    have hpairs {i j : Fin R₁} (h : i < j) : StrictMono ![i, j] := by
      intro l l' hl
      fin_cases l <;> fin_cases l' <;> first | exact h | exact absurd hl (by decide)
    have hcol {i j i' j' : Fin R₁} (h : i < j) (h' : i' < j') (s t) :
        Inc (a (ι (e₁ i)) s) (a (ι (e₁ j)) t) ↔ Inc (a (ι (e₁ i')) s) (a (ι (e₁ j')) t) := by
      have := congr_fun (congr_fun (he₁ 2 le_rfl (OrderEmbedding.ofStrictMono _ (hpairs h))
        (OrderEmbedding.ofStrictMono _ (hpairs h'))) s) t
      simpa using this
    have hR : n₀ ≤ R₁ := by
      obtain ⟨e₀, -⟩ := hR₁ M (fun _ => Classical.arbitrary M) fun _ _ => Classical.arbitrary M
      simpa using Fintype.card_le_of_injective e₀ e₀.injective
    have hlt : (⟨0, by omega⟩ : Fin R₁) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 one_pos
    obtain ⟨b, hb, b', hb', hbb'⟩ := hinc (ι.injective.ne (e₁.injective.ne hlt.ne))
    obtain ⟨s, rfl⟩ : ∃ s, a _ s = b := by rwa [← Finset.mem_coe, ← ha] at hb
    obtain ⟨t, rfl⟩ : ∃ t, a _ t = b' := by rwa [← Finset.mem_coe, ← ha] at hb'
    -- the sequence of the pairs at these positions, and a part of it that is indiscernible
    let c (i : Fin R₁) : Fin (2 * m) → M := pair (a (ι (e₁ i)) s) (a (ι (e₁ i)) t)
    obtain ⟨w, hw⟩ := exists_subset_range D hDn
    let z (l : Fin (n₀ * (2 * m))) : M := w (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    have hz : tupleEntries (D : Set (Fin (2 * m) → M)) ⊆ range z := by
      rintro _ ⟨d, hd, l, rfl⟩
      obtain ⟨i, rfl⟩ := hw hd
      exact ⟨finProdFinEquiv (i, l), by simp only [z, _root_.Equiv.symm_apply_apply]⟩
    obtain ⟨e₂, he₂⟩ := hR₁ M z c
    let i₀ : Fin n₀ := ⟨0, Nat.succ_pos _⟩
    refine hCdiv (g (ι (e₁ (e₂ i₀)))) (c (e₂ i₀)) (hB (haA _ _) (haA _ _))
      ((hψ _ _ _).2 ⟨hx _ _ _ (hag _ _), hx _ _ _ (hag _ _)⟩)
      ⟨fun i => c (e₂ i), ?_, fun i => hB (haA _ _) (haA _ _), fun _ => rfl, fun u hu => ?_⟩
    · rw [hgD]
      exact he₂.mono Finset.Subset.rfl hz
    · obtain ⟨i, j, hij, rfl⟩ : ∃ i j, i < j ∧ u = {i, j} := by
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hu
        rcases lt_or_gt_of_ne hij with h | h
        exacts [⟨i, j, h, rfl⟩, ⟨j, i, h, Finset.pair_comm i j⟩]
      rintro ⟨y, hy⟩
      have h₁ := (hψ _ _ _).1 (hy i (by simp))
      have h₂ := (hψ _ _ _).1 (hy j (by simp))
      exact (hcol hlt (e₂.strictMono hij) s t).1 hbb' ⟨y, h₁.1, h₂.2⟩
  have h₁ : Q.card ≤ (R₂ + 2) * (B.card + 1) ^ n₀ := by
    have := Finset.card_le_mul_card_image_of_maps_to (f := C) (s := Q.attach)
      (t := B.powerset.filter fun C => C.card ≤ n₀) (fun q _ => Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (hCB q), hCn q⟩) (R₂ + 2) hfib
    rw [Finset.card_attach] at this
    exact this.trans (Nat.mul_le_mul_left _ (card_filter_powerset_le B n₀))
  have h₂ : B.card + 1 ≤ 2 * A.card ^ 2 := by
    have h₃ : B.card ≤ A.card ^ 2 := Finset.card_image_le.trans (by rw [Finset.card_product, sq])
    have h₄ : 1 ≤ A.card ^ 2 := Nat.one_le_pow _ _ hA.card_pos
    omega
  calc Q.card ≤ (R₂ + 2) * (B.card + 1) ^ n₀ := h₁
    _ ≤ (R₂ + 2) * (2 * A.card ^ 2) ^ n₀ := by gcongr
    _ = (R₂ + 2) * 2 ^ n₀ * A.card ^ (2 * n₀) := by rw [mul_pow, ← pow_mul, mul_assoc]

/-- **Polynomial bounds imply NTP₂.** If every formula `φ(x; y)`, where `x` is a single variable,
has a polynomial bound, then the theory is NTP₂. -/
theorem Theory.isNTP2_of_forall_hasPolynomialBound
    (h : ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.HasPolynomialBound φ) : T.IsNTP2 := by
  classical
  by_contra hT
  obtain ⟨m, φ, hφ⟩ := exists_hasTreePropertyTwo_fin_one hT
  obtain ⟨m', ψ, hψ⟩ := hφ.exists_isArray_two
  obtain ⟨d, hd⟩ := h m' ψ
  obtain ⟨c, hc⟩ := hd (d + 1)
  -- an array with `d + 1` rows, and the first `l` columns
  obtain ⟨M, _, _, _, b, -, hrow, hpath⟩ := hψ (d + 1)
  let l := c * (d + 1) ^ d + 1
  let A : Finset (Fin m' → M) := Finset.univ.image fun p : Fin (d + 1) × Fin l => b p.1 p.2
  let q (f : Fin (d + 1) → Fin l) : Finset (Fin m' → M) := Finset.univ.image fun i => b i (f i)
  have hq (f : Fin (d + 1) → Fin l) : ∃ x : Fin 1 → M, ∀ e ∈ q f, ψ.Realize (Sum.elim x e) := by
    obtain ⟨x, hx⟩ := hpath fun i => f i
    refine ⟨x, fun e he => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    exact hx i
  have hinc {f g : Fin (d + 1) → Fin l} (hfg : f ≠ g) : ∃ e ∈ q f, ∃ e' ∈ q g,
      ¬ ∃ x : Fin 1 → M, ψ.Realize (Sum.elim x e) ∧ ψ.Realize (Sum.elim x e') := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hfg
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), _,
      Finset.mem_image_of_mem _ (Finset.mem_univ i), fun ⟨x, hx, hx'⟩ => ?_⟩
    refine hrow i {(f i : ℕ), (g i : ℕ)} (Finset.card_pair fun h => hi (Fin.ext h)) ⟨x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨hx, hx'⟩
  have hqinj : Function.Injective q := by
    intro f g hfg
    by_contra hne
    obtain ⟨e, he, e', he', h⟩ := hinc hne
    obtain ⟨x, hx⟩ := hq f
    exact h ⟨x, hx e he, hx e' (hfg ▸ he')⟩
  have hbound := hc M A (Finset.univ.image q)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0, ⟨0, Nat.succ_pos _⟩))⟩
    { subset := fun q' hq' => by
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq'
        intro e he
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
        exact Finset.mem_image_of_mem (fun p : Fin (d + 1) × Fin l => b p.1 p.2)
          (Finset.mem_univ (i, f i))
      card_le := fun q' hq' => by
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq'
        exact Finset.card_image_le.trans (by simp)
      consistent := fun q' hq' => by
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq'
        exact hq f
      inconsistent := fun q' hq' q'' hq'' hne => by
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq'
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq''
        exact hinc fun h => hne (congrArg q h) }
  rw [Finset.card_image_of_injective _ hqinj] at hbound
  have hA : A.card ≤ (d + 1) * l := Finset.card_image_le.trans (by simp)
  have h₁ : l ^ (d + 1) ≤ c * ((d + 1) * l) ^ d := by
    refine le_trans ?_ (hbound.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hA d)))
    simp
  rw [mul_pow, pow_succ, ← mul_assoc, mul_comm] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (Nat.pow_pos (Nat.succ_pos _))
  exact absurd h₂ (Nat.not_succ_le_self _)

end FirstOrder.Language
