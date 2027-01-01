module

public import Formalized.Common.Hyperimaginary.Small
import Formalized.Common.Hyperimaginary.TypeDefinable
import Formalized.Common.Indiscernible
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lattice

/-!
# Nonforking over sets of hyperimaginaries

In `Formalized.Common.Hyperimaginary` the relation `Independent A S B`, "the type of `A` over
`S ∪ B` does not fork over `S`", is defined by means of automorphisms and indiscernible sequences.
This file shows that it is the textbook definition of nonforking if `A` consists of elements of the
monster model. This is true in every theory, also if `S` and `B` are sets of hyperimaginaries.

* `FirstOrder.Language.DividesOver`: a definable set, or the formula that defines it, divides over
  the set `S` of hyperimaginaries.
* `FirstOrder.Language.ForksOver`: the type of the tuple `a` over `S ∪ B` forks over `S`, that is,
  it implies a disjunction of finitely many formulas each of which divides over `S`.
* `FirstOrder.Language.IsMonster.independent_iff_not_forksOver`: for small sets `S` and `B` of
  hyperimaginaries, the set of the members of a small tuple `a` is independent of `B` over `S` if
  and only if the type of `a` over `S ∪ B` does not fork over `S`.
* `FirstOrder.Language.IsMonster.independent_iff_not_forksOver_of_subset_bdd`: the same if `S` is a
  subset of the bounded closure of a small set. This includes the sets `S = bdd A ∩ bdd B`, which
  occur in the definition of 1-based theories.

The proofs follow the usual ones, see K. Tent and M. Ziegler, *A course in model theory*, Section
7.1. A formula that divides over `S` gives an indiscernible sequence, by the standard lemma
(`FirstOrder.Language.IsMonster.exists_indiscernible_equiv`). Conversely, if a type contains no
formula that divides over `S`, then one finds by compactness a tuple that realizes all copies of
this type along an indiscernible sequence (`FirstOrder.Language.IsMonster.notDivides_of_forall`).
-/

@[expose] public section

universe u v w l u₁ u₂

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-! ### The definitions -/

section Definitions

variable {M : Type w} [L.Structure M] {α : Type u₁}

/-- The set `D` of tuples **divides** over the set `S` of hyperimaginaries: for some number `k`
there are automorphisms `σ₀, σ₁, …` over `S` such that no `k` of the sets `{x | σₙ ∘ x ∈ D}` have a
common element. If `D` is defined by the formula `φ(x; d)`, then these sets are defined by the
formulas `φ(x; dₙ)`, where `dₙ` is the preimage of `d` under `σₙ`. So this is the usual definition:
there is a sequence `d₀, d₁, …` of tuples with the same type over `S` as `d` such that no tuple
satisfies `k` of the formulas `φ(x; dₙ)`. -/
def DividesOver (S : Set (Hyperimaginary.{u, v, w, l} L M)) (D : Set (α → M)) : Prop :=
  ∃ (k : ℕ) (σ : ℕ → M ≃[L] M), (∀ n, FixesAll (σ n) S) ∧
    ∀ s : Finset ℕ, s.card = k → ¬∃ x : α → M, ∀ n ∈ s, σ n ∘ x ∈ D

/-- The type of the tuple `a` over `S ∪ B` **forks** over `S`: it implies a disjunction of finitely
many formulas, with arbitrary parameters, each of which divides over `S`. Here `S` and `B` are sets
of hyperimaginaries, and `𝓓` is the set of the definable sets that belong to these formulas. In a
monster model, if `S` and `B` are small, the tuples with the same type over `S ∪ B` as `a` are the
images of `a` under the automorphisms over `S ∪ B`. -/
def ForksOver (S B : Set (Hyperimaginary.{u, v, w, l} L M)) (a : α → M) : Prop :=
  ∃ 𝓓 : Set (Set (α → M)), 𝓓.Finite ∧
    (∀ D ∈ 𝓓, (Set.univ : Set M).Definable L D ∧ DividesOver S D) ∧
    ∀ σ : M ≃[L] M, FixesAll σ (S ∪ B) → ∃ D ∈ 𝓓, σ ∘ a ∈ D

/-- Forking over `S` depends only on the automorphisms that fix `S`. -/
theorem ForksOver.congr {S S' B : Set (Hyperimaginary.{u, v, w, l} L M)} {a : α → M}
    (h : ForksOver S B a) (hS : ∀ σ : M ≃[L] M, FixesAll σ S ↔ FixesAll σ S') :
    ForksOver S' B a := by
  simpa only [ForksOver, DividesOver, fixesAll_union, hS] using h

/-- Independence over `S` depends only on the automorphisms that fix `S`. -/
theorem Independent.congr {A S S' B : Set (Hyperimaginary.{u, v, w, l} L M)}
    (h : Independent A S B) (hS : ∀ σ : M ≃[L] M, FixesAll σ S ↔ FixesAll σ S') :
    Independent A S' B := by
  simpa only [Independent, NotDivides, IndiscernibleOver, fixesAll_union, hS] using h

/-- A formula contains only finitely many variables. So the condition that some tuple `x` satisfies
the formula `φ(y; x)` is a definable condition on `y`, also if the tuple `x` is infinite. -/
theorem _root_.Set.Definable.exists_tuple {A : Set M} {β : Type u₂} {Y : Set (β ⊕ α → M)}
    (hY : A.Definable L Y) : A.Definable L {y : β → M | ∃ x : α → M, Sum.elim y x ∈ Y} := by
  classical
  rcases Set.eq_empty_or_nonempty {y : β → M | ∃ x : α → M, Sum.elim y x ∈ Y} with h | h
  · exact h ▸ Set.definable_empty
  rcases isEmpty_or_nonempty M with hM | ⟨⟨c⟩⟩
  · have : Subsingleton (β → M) := ⟨fun y y' => funext fun b => hM.elim (y b)⟩
    exact Subsingleton.eq_univ_of_nonempty h ▸ Set.definable_univ
  obtain ⟨φ, rfl⟩ := hY
  let V : Finset α := φ.freeVarFinset.toRight
  let f : φ.freeVarFinset → β ⊕ V := fun z => match z with
    | ⟨.inl b, _⟩ => .inl b
    | ⟨.inr i, hi⟩ => .inr ⟨i, Finset.mem_toRight.2 hi⟩
  have hf (y : β → M) (x : α → M) : (φ.restrictFreeVar f).Realize (Sum.elim y fun i : V => x i)
      default ↔ φ.Realize (Sum.elim y x) := by
    refine BoundedFormula.realize_restrictFreeVar (Sum.elim y x) ?_
    rintro ⟨z | z, hz⟩ <;> rfl
  have : A.Definable L {v : β ⊕ V → M | (φ.restrictFreeVar f).Realize v default} :=
    ⟨φ.restrictFreeVar f, rfl⟩
  convert this.exists_of_finite using 1
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, (hf y x).2 hx⟩
  · rintro ⟨z, hz⟩
    refine ⟨fun i => if hi : i ∈ V then z ⟨i, hi⟩ else c, (hf y _).1 ?_⟩
    simpa using hz

end Definitions

variable {𝕄 : Type (l + 1)} [L.Structure 𝕄] {S B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}

/-! ### Indiscernible sequences of conjugates -/

/-- **The standard lemma for sequences of conjugates.** Let `W` be a small set of elements that
contains the members of a representative of each `e ∈ S`. For every sequence `c` of automorphisms
over `S` there is a sequence `s` of automorphisms over `S` with the following properties:
* `s 0` fixes the elements of `W`;
* the images of `W` under `s 0, s 1, …` form a sequence that is indiscernible over `S`;
* each type-definable condition on `m` copies of `W` that holds for all increasing subsequences of
  the images of `W` under `c 0, c 1, …` also holds for those under `s 0, s 1, …`. -/
theorem IsMonster.exists_indiscernible_equiv (h : L.IsMonster univ.{l, l + 1} 𝕄) {W : Set 𝕄}
    [Small.{l} W] (hW : ∀ e ∈ S, ∀ i, e.rep i ∈ W) (c : ℕ → 𝕄 ≃[L] 𝕄) (hc : ∀ n, FixesAll (c n) S) :
    ∃ s : ℕ → 𝕄 ≃[L] 𝕄, (∀ w ∈ W, s 0 w = w) ∧ (∀ n, FixesAll (s n) S) ∧
      (∀ (m : ℕ) (i j : Fin m ↪o ℕ), ∃ g : 𝕄 ≃[L] 𝕄, FixesAll g S ∧
        ∀ p, ∀ w ∈ W, g (s (i p) w) = s (j p) w) ∧
      ∀ (m : ℕ) (Z : Set (Fin m × W → 𝕄)), (∅ : Set 𝕄).TypeDefinable L Z →
        (∀ f : Fin m → ℕ, StrictMono f → (fun x => c (f x.1) x.2) ∈ Z) →
          ∀ f : Fin m → ℕ, StrictMono f → (fun x => s (f x.1) x.2) ∈ Z := by
  obtain ⟨E, hE, -, hcE⟩ := h.isSaturated.exists_isIndiscernibleSeq aleph0_lt_univ.le (A := ∅)
    (mk_lt_univ _) (lift_mk_lt_lift_univ W) (fun n w => c n w) (I := ℕ)
    (lift_mk_lt_lift_univ.{l, 0} ℕ)
  have hcE (m : ℕ) (Z : Set (Fin m × W → 𝕄)) (hZ : (∅ : Set 𝕄).TypeDefinable L Z)
      (hcZ : ∀ f : Fin m → ℕ, StrictMono f → (fun x => c (f x.1) x.2) ∈ Z) (f : Fin m → ℕ)
      (hf : StrictMono f) : (fun x => E (f x.1) x.2) ∈ Z := by
    obtain ⟨𝓕, h𝓕, rfl⟩ := hZ
    intro Y hY
    obtain ⟨ψ, rfl⟩ := h𝓕 Y hY
    exact hcE m ψ (fun f hf => hcZ f hf _ hY) f hf
  -- every member of the sequence `E` is a copy of `W`
  have ht (n : ℕ) : ∃ t : 𝕄 ≃[L] 𝕄, ∀ w : W, t w = E n w := by
    have := hcE 1 _ ((Set.typeDefinable_setOf_sameTypeOver (A := ∅) ((↑) : W → 𝕄)).preimage_comp
      (Prod.mk 0)) (fun f _ => (c (f 0)).sameTypeOver (A := ∅) (by simp) _) (fun _ => n)
        (Subsingleton.strictMono _)
    exact h.exists_equiv_of_sameType (lift_mk_lt_lift_univ W) (sameTypeOver_empty_iff.1 this)
  choose t ht using ht
  have hs (n : ℕ) : FixesAll ((t 0).symm.comp (t n)) S := fun e he => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (Hyperimaginary.map_congr (τ := Equiv.refl L 𝕄) fun i =>
        (t 0).symm_apply_apply _).trans e.map_refl
    · have := hcE 2 _ (e.sort.typeDefinable.preimage_comp
        (Sum.elim (fun i => (0, ⟨e.rep i, hW e he i⟩)) fun i => (1, ⟨e.rep i, hW e he i⟩)))
        (fun f _ => e.sort.rel.trans (Hyperimaginary.map_eq_self_iff.1 (hc (f 0) e he))
          (e.sort.rel.symm (Hyperimaginary.map_eq_self_iff.1 (hc (f 1) e he)))) ![0, n]
        (by simpa [Fin.strictMono_iff_lt_succ] using hn)
      rw [← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff, Hyperimaginary.map_eq_of,
        Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of]
      have hE (n : ℕ) : t n ∘ e.rep = fun i => E n ⟨e.rep i, hW e he i⟩ := funext fun i =>
        ht n ⟨e.rep i, hW e he i⟩
      rw [hE, hE]
      exact e.sort.rel.symm this
  refine ⟨fun n => (t 0).symm.comp (t n), fun w hw => (t 0).symm_apply_apply w, hs,
    fun m i j => ?_, fun m Z hZ hcZ f hf => ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_equiv_of_sameType (lift_mk_lt_lift_univ (Fin m × W))
      (isIndiscernibleSeq_empty_iff.1 hE m i j i.strictMono j.strictMono)
    have hg' (p : Fin m) (w) (hw : w ∈ W) :
        ((t 0).symm.comp (g.comp (t 0))) ((t 0).symm (t (i p) w)) = (t 0).symm (t (j p) w) := by
      refine congrArg (t 0).symm ?_
      change g (t 0 ((t 0).symm (t (i p) w))) = _
      rw [(t 0).apply_symm_apply, ht (i p) ⟨w, hw⟩, ht (j p) ⟨w, hw⟩]
      exact hg (p, ⟨w, hw⟩)
    rcases m with _ | m
    · exact ⟨Equiv.refl L 𝕄, fixesAll_refl S, finZeroElim⟩
    · refine ⟨_, fun e he => ?_, hg'⟩
      conv_lhs => rw [← hs (i 0) e he]
      rw [Hyperimaginary.map_map]
      exact (Hyperimaginary.map_congr fun x => hg' 0 _ (hW e he x)).trans (hs (j 0) e he)
  · refine (hZ.equiv_comp_mem_iff (t 0).symm (by simp) _).2 ?_
    convert hcE m Z hZ hcZ f hf using 1
    exact funext fun x => ht _ _

/-! ### Independence implies nonforking -/

/-- If the type of the tuple `a` over `S ∪ B` forks over `S`, then the set of the members of `a` is
not independent of `B` over `S`. -/
theorem IsMonster.not_forksOver_of_independent (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} S]
    [Small.{l} B] {α : Type u₁} [Small.{l} α] {a : α → 𝕄}
    (ha : Independent (Hyperimaginary.ofElem '' Set.range a) S B) : ¬ForksOver S B a := by
  classical
  rintro ⟨𝓓, hfin, h𝓓, hcov⟩
  -- the finitely many definable sets are definable over a finite set `P`
  obtain ⟨P, hP, hPD⟩ : ∃ P : Set 𝕄, P.Finite ∧ ∀ D ∈ 𝓓, P.Definable L D := by
    choose! P _ hP using fun D hD => Set.definable_iff_finitely_definable.1 (h𝓓 D hD).1
    exact ⟨⋃ D ∈ 𝓓, P D, Set.Finite.biUnion hfin fun D _ => (P D).finite_toSet,
      fun D hD => (hP D hD).mono (Set.subset_biUnion_of_mem (u := fun D => (P D : Set 𝕄)) hD)⟩
  have := hP.to_subtype
  let B' : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄) := B ∪ Hyperimaginary.ofElem '' P
  obtain ⟨σ, hσ, hnd⟩ := ha B' inferInstance Set.subset_union_left
  obtain ⟨D, hD, haD⟩ := hcov σ hσ
  obtain ⟨-, k, c, hc, hk⟩ := h𝓓 D hD
  -- replace the conjugates of `D` by the conjugates along an indiscernible sequence
  let W : Set 𝕄 := P ∪ ⋃ e : ↥(S ∪ B'), Set.range e.1.rep
  have hW : ∀ e ∈ S ∪ B', ∀ i, e.rep i ∈ W := fun e he i =>
    .inr (Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩)
  obtain ⟨s, hs0, hsS, hsi, hsZ⟩ := h.exists_indiscernible_equiv (fun e he => hW e (.inl he))
    (fun n => (c n).symm) fun n => (hc n).symm
  have hsk : ¬∃ x : α → 𝕄, ∀ p : Fin k, (s p).symm ∘ x ∈ D := by
    obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1
      ((hPD D hD).mono (Set.subset_union_left : P ⊆ W))
    have key (τ : 𝕄 ≃[L] 𝕄) (x : α → 𝕄) : φ.Realize (Sum.elim (fun w : W => τ w) x) ↔
        φ.Realize (Sum.elim ((↑) : W → 𝕄) (τ.symm ∘ x)) := by
      refine (τ.symm.sameType _ φ).trans (iff_of_eq (congrArg _ ?_))
      rw [Sum.comp_elim]
      exact congrArg (Sum.elim · _) (funext fun w => τ.symm_apply_apply _)
    -- the condition on `k` copies of `W` that the corresponding formulas have no common solution
    have hZ : (∅ : Set 𝕄).Definable L
        (⋂ p : Fin k, (· ∘ Sum.map (Prod.mk p) id) ⁻¹' {v : W ⊕ α → 𝕄 | φ.Realize v}) :=
      Set.definable_iInter_of_finite fun p => (Set.empty_definable_iff.2 ⟨φ, rfl⟩).preimage_comp _
    have hmem (y : Fin k × W → 𝕄) (x : α → 𝕄) : Sum.elim y x ∈
        (⋂ p : Fin k, (· ∘ Sum.map (Prod.mk p) id) ⁻¹' {v : W ⊕ α → 𝕄 | φ.Realize v}) ↔
          ∀ p, φ.Realize (Sum.elim (fun w => y (p, w)) x) := by
      simp only [Set.mem_iInter, Set.mem_preimage, Sum.elim_comp_map]
      rfl
    have := hsZ k _ hZ.exists_tuple.compl.typeDefinable (fun f hf ⟨x, hx⟩ => ?_) Fin.val
      Fin.val_strictMono
    · exact fun ⟨x, hx⟩ => this ⟨x, (hmem _ x).2 fun p => (key (s p) x).2 (hx p)⟩
    · refine hk (Finset.univ.map ⟨f, hf.injective⟩) (by simp) ⟨x, fun n hn => ?_⟩
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hn
      exact (key (c (f p)).symm x).1 ((hmem _ x).1 hx p)
  -- the sequence of hyperimaginaries
  obtain ⟨τ, hτ⟩ := hnd (fun n e => e.1.map (s n))
    (fun e => (Hyperimaginary.map_congr (τ := Equiv.refl L 𝕄) fun i =>
      hs0 _ (hW _ (.inr e.2) i)).trans e.1.map_refl) fun m i j => by
        obtain ⟨g, hg, hg'⟩ := hsi m i j
        exact ⟨g, hg, fun p e => (Hyperimaginary.map_map _ _ _).trans
          (Hyperimaginary.map_congr fun x => hg' p _ (hW _ (.inr e.2) x))⟩
  -- the common tuple `x` for all members of the sequence lies in all conjugates of `D`
  have hx (n : ℕ) : τ n ∘ σ ∘ a = τ 0 ∘ σ ∘ a := funext fun i => Hyperimaginary.ofElem_inj.1
    ((hτ n).2.2 (.ofElem (σ (a i))) ⟨.ofElem (a i), ⟨a i, ⟨i, rfl⟩, rfl⟩, rfl⟩)
  refine hsk ⟨τ 0 ∘ σ ∘ a, fun p => hx p ▸ ?_⟩
  refine ((hPD D hD).equiv_comp_mem_iff ((s p).symm.comp (τ p)) (fun q hq => ?_) _).2 haD
  refine (congrArg (s p).symm ?_).trans ((s p).symm_apply_apply q)
  exact Hyperimaginary.ofElem_inj.1 ((hτ p).2.1 ⟨.ofElem q, .inr ⟨q, hq, rfl⟩⟩)

/-! ### Nonforking implies independence -/

/-- Let `W` be a small set of elements that contains the members of a representative of each `e` in
`S ∪ B`. If the tuple `a` lies in no set that is definable over `W` and divides over `S`, then the
type of `a` over `S ∪ B` does not divide over `S`. -/
theorem IsMonster.notDivides_of_forall (h : L.IsMonster univ.{l, l + 1} 𝕄) {W : Set 𝕄}
    [Small.{l} W] (hW : ∀ e ∈ S ∪ B, ∀ i, e.rep i ∈ W) {α : Type u₁} [Small.{l} α] {a : α → 𝕄}
    (ha : ∀ D : Set (α → 𝕄), W.Definable L D → DividesOver S D → a ∉ D) :
    NotDivides (Hyperimaginary.ofElem '' Set.range a) S B := by
  classical
  intro b hb hind
  -- the members of the sequence are the images of `B` under automorphisms `c n` over `S`
  have hc (n : ℕ) : ∃ c : 𝕄 ≃[L] 𝕄, FixesAll c S ∧ ∀ e : B, e.1.map c = b n e := by
    obtain ⟨c, hc, hcb⟩ := hind 1
      (OrderEmbedding.ofStrictMono (fun _ => 0) (Subsingleton.strictMono _))
      (OrderEmbedding.ofStrictMono (fun _ => n) (Subsingleton.strictMono _))
    exact ⟨c, hc, fun e => by simpa [hb] using hcb 0 e⟩
  choose c hcS hcb using hc
  -- Look for a tuple `x` and copies `W₀, W₁, …` of `W` such that `Wₙ, x` has the same type as
  -- `W, a`, and such that `Wₙ` contains representatives of the images of `S ∪ B` under `c n`.
  let X : (ℕ × {D : Set (W ⊕ α → 𝕄) // (∅ : Set 𝕄).Definable L D ∧ Sum.elim (↑) a ∈ D}) ⊕
      (ℕ × ↥(S ∪ B)) → Set ((ℕ × W) ⊕ α → 𝕄) :=
    Sum.elim (fun p => {v | v ∘ Sum.map (Prod.mk p.1) id ∈ p.2.1}) fun p =>
      {v | p.2.1.sort.rel (c p.1 ∘ p.2.1.rep) fun i => v (.inl (p.1, ⟨_, hW _ p.2.2 i⟩))}
  obtain ⟨v, hv⟩ : (⋂ i, X i).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := ⋃ n, c n '' W)
      (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (⟨n, D⟩ | ⟨n, e⟩)
      · exact ((D.2.1.preimage_comp _).mono (Set.empty_subset _)).typeDefinable
      · have hsub : Set.range (c n ∘ e.1.rep) ⊆ ⋃ n, c n '' W := Set.range_subset_iff.2 fun i =>
          Set.mem_iUnion.2 ⟨n, _, hW _ e.2 i, rfl⟩
        exact ((e.1.sort.typeDefinable_rel_left (c n ∘ e.1.rep)).mono hsub).preimage_comp
          fun i => (.inl (n, ⟨e.1.rep i, hW _ e.2 i⟩) : (ℕ × W) ⊕ α)
    · -- Finitely many conditions mention finitely many copies of `W` and one definable set `D`.
      obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ s, (Sum.elim Prod.fst Prod.fst i : ℕ) < N :=
        ⟨_, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := Sum.elim Prod.fst Prod.fst) hi)⟩
      let D : Set (W ⊕ α → 𝕄) := ⋂ p ∈ s.toLeft, p.2.1
      have hD : (∅ : Set 𝕄).Definable L D := Set.definable_biInter_finset (fun p => p.2.2.1) _
      -- As `D` does not divide, `N` of its conjugates under the `c n` have a common element.
      obtain ⟨t, htN, x, hx⟩ : ∃ t : Finset ℕ, t.card = N ∧ ∃ x : α → 𝕄, ∀ n ∈ t,
          Sum.elim (↑) ((c n).symm ∘ x) ∈ D := by
        by_contra! hno
        obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 hD
        refine ha {x | Sum.elim (↑) x ∈ D} (Set.definable_iff_exists_formula_sum.2 ⟨φ, ?_⟩)
          ⟨N, fun n => (c n).symm, fun n => (hcS n).symm, fun t ht ⟨x, hx⟩ => ?_⟩
          (Set.mem_iInter₂.2 fun p _ => p.2.2.2)
        · rw [hφ]
          rfl
        · obtain ⟨n, hn, hxn⟩ := hno t ht x
          exact hxn (hx n hn)
      -- By indiscernibility we can assume that these are the first `N` conjugates.
      obtain ⟨g, hg, hgb⟩ := hind N (t.orderEmbOfFin htN) (Fin.valOrderEmb N)
      let j (n : ℕ) : ℕ := if hn : n < N then t.orderEmbOfFin htN ⟨n, hn⟩ else 0
      have hj (n : ℕ) (hn : n < N) : j n = t.orderEmbOfFin htN ⟨n, hn⟩ := dite_eq_left hn
      refine ⟨Sum.elim (fun p => g (c (j p.1) p.2)) (g ∘ x), Set.mem_iInter₂.2 ?_⟩
      rintro (⟨n, D'⟩ | ⟨n, e⟩) hi
      · have hxn := Set.mem_iInter₂.1 (hx (j n) (hj n (hN _ hi) ▸ t.orderEmbOfFin_mem htN _)) _
          (Finset.mem_toLeft.2 hi)
        have := (D'.2.1.equiv_comp_mem_iff (g.comp (c (j n))) (by simp) _).2 hxn
        change _ ∈ D'.1
        convert this using 1
        funext z
        rcases z with z | z
        · rfl
        · exact congrArg g ((c (j n)).apply_symm_apply _).symm
      · refine Hyperimaginary.of_eq_of.1 ?_
        change Hyperimaginary.of _ (c n ∘ e.1.rep) = .of _ (g.comp (c (j n)) ∘ e.1.rep)
        rw [← Hyperimaginary.map_eq_of, ← Hyperimaginary.map_eq_of, ← Hyperimaginary.map_map]
        rcases e with ⟨e, he | he⟩
        · rw [hcS n e he, hcS (j n) e he, hg e he]
        · have := hgb ⟨n, hN _ hi⟩ ⟨e, he⟩
          rw [← hj n (hN _ hi)] at this
          rw [hcb n ⟨e, he⟩, hcb (j n) ⟨e, he⟩, this]
          rfl
  rw [Set.mem_iInter] at hv
  -- the solution gives the automorphisms
  have hτ (n : ℕ) : ∃ τ : 𝕄 ≃[L] 𝕄, ∀ z, τ (Sum.elim ((↑) : W → 𝕄) a z) =
      v (Sum.map (Prod.mk n) id z) := by
    refine h.exists_equiv_of_sameType (lift_mk_lt_lift_univ (W ⊕ α)) (sameTypeOver_empty_iff.1
      (sameTypeOver_iff_forall_definable.2 fun D hD => ⟨fun haD => hv (.inl (n, ⟨D, hD, haD⟩)),
        fun hvD => by_contra fun haD => hv (.inl (n, ⟨Dᶜ, hD.compl, haD⟩)) hvD⟩))
  choose τ hτ using hτ
  have hτe (n : ℕ) (e : ↥(S ∪ B)) : e.1.map (τ n) = e.1.map (c n) := by
    rw [Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of,
      show τ n ∘ e.1.rep = _ from funext fun i => hτ n (.inl ⟨_, hW _ e.2 i⟩)]
    exact e.1.sort.rel.symm (hv (.inr (n, e)))
  refine ⟨τ, fun n => ⟨fun e he => (hτe n ⟨e, .inl he⟩).trans (hcS n e he),
    fun e => (hτe n ⟨e, .inr e.2⟩).trans (hcb n e), ?_⟩⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact congrArg Hyperimaginary.ofElem ((hτ n (.inr i)).trans (hτ 0 (.inr i)).symm)

/-- If the type of the tuple `a` over `S ∪ B` does not fork over `S`, then the set of the members of
`a` is independent of `B` over `S`. -/
theorem IsMonster.independent_of_not_forksOver (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} S]
    {α : Type u₁} [Small.{l} α] {a : α → 𝕄} (ha : ¬ForksOver S B a) :
    Independent (Hyperimaginary.ofElem '' Set.range a) S B := by
  classical
  intro B' _ hBB'
  let W : Set 𝕄 := ⋃ e : ↥(S ∪ B'), Set.range e.1.rep
  have hW : ∀ e ∈ S ∪ B', ∀ i, e.rep i ∈ W := fun e he i => Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩
  -- By compactness some conjugate of `a` lies in no set over `W` that divides over `S`.
  let U : Set 𝕄 := W ∪ Set.range a
  let X : Option {D : Set (α → 𝕄) // W.Definable L D ∧ DividesOver S D} → Set (U → 𝕄) := fun o =>
    o.elim {x | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (S ∪ B) ∧ ∀ w : U, σ w = x w}
      fun D => ((· ∘ fun i => ⟨a i, .inr ⟨i, rfl⟩⟩) ⁻¹' D.1)ᶜ
  obtain ⟨x, hx⟩ : (⋂ i, X i).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := U) (mk_lt_univ _)
      (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (_ | D)
      · refine h.typeDefinable_setOf_conjugate fun e he => Set.range_subset_iff.2 fun i => .inl ?_
        exact hW e (Set.union_subset_union_right S hBB' he) i
      · exact ((D.2.1.mono Set.subset_union_left).preimage_comp _).compl.typeDefinable
    · by_contra hno
      refine ha ⟨_, s.eraseNone.finite_toSet.image Subtype.val, ?_, fun σ hσ => ?_⟩
      · rintro _ ⟨D, -, rfl⟩
        exact ⟨D.2.1.mono (Set.subset_univ _), D.2.2⟩
      · by_contra! hD
        refine hno ⟨fun w => σ w, Set.mem_iInter₂.2 ?_⟩
        rintro (_ | D) hi
        · exact ⟨σ, hσ, fun _ => rfl⟩
        · exact hD D ⟨D, Finset.mem_coe.2 (Finset.mem_eraseNone.2 hi), rfl⟩
  rw [Set.mem_iInter] at hx
  obtain ⟨σ, hσ, hσx⟩ := hx none
  refine ⟨σ, hσ, ?_⟩
  have himage : Hyperimaginary.map σ '' (Hyperimaginary.ofElem '' Set.range a) =
      Hyperimaginary.ofElem '' Set.range (σ ∘ a) := by
    rw [Set.range_comp, Set.image_image, Set.image_image]
    rfl
  exact himage ▸ h.notDivides_of_forall hW fun D hD hdiv hσD => hx (some ⟨D, hD, hdiv⟩)
    ((congrArg (· ∈ D) (funext fun i => hσx ⟨a i, .inr ⟨i, rfl⟩⟩)).mp hσD)

/-! ### Independence is nonforking -/

/-- **Independence is nonforking.** Let `S` and `B` be small sets of hyperimaginaries of the monster
model, and let `a` be a small tuple of elements. The set of the members of `a` is independent of `B`
over `S` if and only if the type of `a` over `S ∪ B` does not fork over `S`. -/
theorem IsMonster.independent_iff_not_forksOver (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} S]
    [Small.{l} B] {α : Type u₁} [Small.{l} α] {a : α → 𝕄} :
    Independent (Hyperimaginary.ofElem '' Set.range a) S B ↔ ¬ForksOver S B a :=
  ⟨h.not_forksOver_of_independent, h.independent_of_not_forksOver⟩

/-- **Independence is nonforking**, also over subsets `S` of the bounded closure of a small set `A`
of hyperimaginaries, for example over `S = bdd A ∩ bdd B`. The language has to be small. -/
theorem IsMonster.independent_iff_not_forksOver_of_subset_bdd (h : L.IsMonster univ.{l, l + 1} 𝕄)
    [Nonempty 𝕄] [Small.{l} L.Symbols] {A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} [Small.{l} A]
    (hS : S ⊆ bdd A) [Small.{l} B] {α : Type u₁} [Small.{l} α] {a : α → 𝕄} :
    Independent (Hyperimaginary.ofElem '' Set.range a) S B ↔ ¬ForksOver S B a := by
  obtain ⟨S₀, -, _, hS₀⟩ := exists_small_fixesAll_iff h hS
  have := h.independent_iff_not_forksOver (S := S₀) (B := B) (a := a)
  exact ⟨fun ha hf => this.1 (ha.congr hS₀) (hf.congr hS₀),
    fun ha => (this.2 fun hf => ha (hf.congr fun σ => (hS₀ σ).symm)).congr fun σ => (hS₀ σ).symm⟩

end FirstOrder.Language
