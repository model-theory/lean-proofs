module

public import Formalized.Common.DividesWith
public import Formalized.P0103.Defs
import Formalized.Common.NTP2
import Formalized.Common.SetsPattern
import Formalized.P0046.RowPattern
import Formalized.P0103.Compactness
import Formalized.P0103.Definable
import Formalized.P0103.Ramsey
import Formalized.P0103.Selection
import Mathlib.Data.Finset.Sort

/-!
# NTP₂ theories have strong ULCFS

Let `T` be a complete NTP₂ theory, let `φ(x; y)` be a formula and `k` a number. We show that
`φ(x; y)` has strong ULCFS for `k`.

1. There are a finite set `Δ`, a number `N` and a number `r` such that among any `r` formulas
   `φ(x; bᵢ)` with a common solution there is one that does not `(Δ, N, k)`-divide over the
   parameters of the others. This follows from the resilience of `T` by compactness.
2. A tuple `z` *protects* `b` if `φ(x; b)` does not `(Δ, N, k)`-divide over the entries of `z`. Let
   `ψ(z; y)` be the formula that says this. If `φ(x; b)` `k`-divides over `C`, then `ψ(z; b)`
   `R`-divides over `C`, for a number `R` that does not depend on `b` and `C`. For if a tuple `z`
   protects many terms of a sequence that shows that `φ(x; b)` divides, then by Ramsey's theorem
   some of these terms form a sequence that is indiscernible for `Δ` over `z`, and `z` does not
   protect the first term of this sequence.
3. Suppose that `φ(x; y)` does not have strong ULCFS for `k`. Then the combinatorial theorem in
   `Formalized.P0103.Selection` gives, for every `d`, tuples `c₀, …, c_{d-1}` and tuples `b_S`, for
   all sets `S` of indices, such that `cᵢ` protects `b_S` for `i ∉ S`, and `φ(x; b_S)` divides over
   the entries of the `cᵢ` with `i ∈ S`. By the second step this is a pattern for the formula
   `ψ(z; y)`. In an NTP₂ theory the size of such patterns is bounded, by a theorem of I. Kaplan and
   P. Simon (`FirstOrder.Language.Theory.IsNTP2.exists_forall_not_isSetsPattern`).

* `FirstOrder.Language.Theory.IsNTP2.hasStrongULCFSFor`: **the theorem**.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {n m k : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}

/-- A satisfiable theory has a monster model in the universe of the language. -/
theorem Theory.IsSatisfiable.exists_bigMonster (hT : T.IsSatisfiable) :
    ∃ (κ : Cardinal.{max u v}) (𝕄 : Type (max u v)) (_ : L.Structure 𝕄),
      RegularUncountable κ ∧ BigMonster L κ 𝕄 ∧ Nonempty 𝕄 ∧ 𝕄 ⊨ T := by
  obtain ⟨𝕄, h𝕄⟩ := hT.exists_isMonster (Order.succ (max ℵ₀ L.card))
  exact ⟨_, 𝕄, inferInstance, ⟨isRegular_succ (le_max_left _ _),
    (le_max_left _ _).trans_lt (Order.lt_succ _)⟩, ⟨h𝕄, by simp⟩, inferInstance, inferInstance⟩

/-- **A finite test for dividing.** Let `T` be a complete NTP₂ theory. There are a finite set `Δ` of
formulas and numbers `N` and `r` such that among any `r` formulas `φ(x; bᵢ)` with a common solution
there is one that does not `(Δ, N, k)`-divide over the parameters of the others. -/
theorem Theory.IsNTP2.exists_forall_not_dividesInside (hT : T.IsNTP2) (hc : T.IsComplete)
    (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) :
    ∃ (Δ : Finset (SequenceFormula L (Fin m))) (N r : ℕ), ∀ (M : Type (max u v)) [L.Structure M]
      [Nonempty M] [M ⊨ T] (b : Fin r → Fin m → M),
      (∃ a : Fin n → M, ∀ i, φ.Realize (Sum.elim a (b i))) →
        ∃ i, ¬ φ.DividesInside Δ N k (b i) (entries b {i}ᶜ) univ := by
  obtain ⟨κ, 𝕄, _, _, _, _, _⟩ := hc.1.exists_bigMonster
  obtain ⟨r, hr⟩ := hT.exists_forall_not_dividesWith (𝕄 := 𝕄) (κ := κ) φ k
  by_contra! h
  have hrange {M : Type (max u v)} (x : Fin r × Fin m → M) (i : Fin r) :
      range (x ∘ fun p : {j // j ≠ i} × Fin m => (p.1.1, p.2)) =
        entries (fun j l => x (j, l)) {i}ᶜ := by
    ext y
    simp [entries]
  obtain ⟨x, hx, hdiv⟩ := exists_forall_dividesWith (φ := φ) (k := k) hc (𝕄 := 𝕄) (κ := κ)
    (φ.commonSolution (Fin r)) (fun i l => (i, l))
    (fun i (p : {j // j ≠ i} × Fin m) => (p.1.1, p.2)) fun Δ N => by
      obtain ⟨M, _, _, _, b, ⟨a, ha⟩, hb⟩ := h Δ N r
      refine ⟨M, inferInstance, inferInstance, inferInstance, fun p => b p.1 p.2,
        Formula.realize_commonSolution.2 ⟨a, ha⟩, fun i => ?_⟩
      rw [hrange]
      exact hb i
  obtain ⟨i, hi⟩ := hr (fun i l => x (i, l)) (Formula.realize_commonSolution.1 hx)
  refine hi ?_
  have := hdiv i
  rwa [hrange] at this

/-- The formula `y = (z₁, …, zₘ)`. -/
noncomputable def eqSequenceFormula (L : Language.{u, v}) (m : ℕ) : SequenceFormula L (Fin m) :=
  ⟨1, m, Formula.iInf fun l : Fin m =>
    (Term.var (.inl (0, l))).equal (Term.var (.inr l))⟩

/-- If `Δ` contains the formula `y = z` and `k ≤ N`, then a consistent formula `φ(x; b)` does not
`(Δ, N, k)`-divide over a set that contains the entries of `b`. -/
theorem Formula.not_dividesInside_of_mem {M : Type w} [L.Structure M] {a : Fin n → M}
    {b : Fin m → M} (hφ : φ.Realize (Sum.elim a b)) {Δ : Finset (SequenceFormula L (Fin m))}
    (hΔ : eqSequenceFormula L m ∈ Δ) {N : ℕ} (hk : k ≤ N) {C : Set M} (hb : ∀ l, b l ∈ C)
    (B : Set (Fin m → M)) : ¬ φ.DividesInside Δ N k b C B := by
  rintro ⟨c, hc, -, h₀, h⟩
  have hc' (i : Fin N) : c i = b := by
    have h₁ : 0 < N := i.pos
    have := hc _ hΔ b hb (fun _ => i) (fun _ => ⟨0, h₁⟩) (Subsingleton.strictMono (α := Fin 1) _)
      (Subsingleton.strictMono (α := Fin 1) _)
    simp only [eqSequenceFormula, Formula.realize_iInf, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, h₀ h₁] at this
    exact funext (this.2 (by simp))
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := k)
    (by simpa using hk)
  exact h s hs ⟨a, fun i _ => by rwa [hc' i]⟩

/-- **Protection divides.** Let `ψ(z; y)` be the formula which says that `φ(x; y)` does not
`(Δ, N, k)`-divide over the entries of `z`. Then there is a number `R` such that `ψ(z; b)`
`R`-divides over `C` whenever `φ(x; b)` `k`-divides over `C`. -/
theorem Formula.exists_forall_dividesWith_of_iff {s N : ℕ} (hN : 1 ≤ N)
    {Δ : Finset (SequenceFormula L (Fin m))} {ψ : L.Formula (Fin s ⊕ Fin m)} {𝕄 : Type w}
    [L.Structure 𝕄] (hψ : ∀ (z : Fin s → 𝕄) (b : Fin m → 𝕄), ψ.Realize (Sum.elim z b) ↔
      ¬ φ.DividesInside Δ N k b (range z) univ) :
    ∃ R : ℕ, ∀ {b : Fin m → 𝕄} {C : Set 𝕄}, φ.DividesWith k b C → ψ.DividesWith R b C := by
  obtain ⟨R, hR⟩ := exists_forall_exists_isIndiscernibleFor.{u, v, w} Δ s N
  refine ⟨R, fun {b C} ⟨c, hc, hk⟩ => ⟨c, hc, fun t ht ⟨z, hz⟩ => ?_⟩⟩
  let e₀ := t.orderEmbOfFin ht
  obtain ⟨e, he⟩ := hR 𝕄 z fun i => c (e₀ i)
  refine (hψ z _).1 (hz (e₀ (e ⟨0, hN⟩)) (t.orderEmbOfFin_mem ht _))
    ⟨_, he, fun _ => mem_univ _, fun _ => rfl, fun t' ht' ⟨a, ha⟩ => ?_⟩
  refine hk (t'.map (e.trans e₀).toEmbedding) (by rwa [Finset.card_map]) ⟨a, fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact ha j hj

/-- **NTP₂ theories have strong ULCFS.** Let `T` be a complete NTP₂ theory. Then every formula
`φ(x; y)` in finitely many variables has strong uniform local character over finite sets in `T`, for
every number `k`. -/
theorem Theory.IsNTP2.hasStrongULCFSFor (hT : T.IsNTP2) (hc : T.IsComplete)
    (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) : T.HasStrongULCFSFor φ k := by
  classical
  obtain ⟨κ, 𝕄, _, _, _, _, _⟩ := hc.1.exists_bigMonster
  -- the finite test `(Δ₀, N₀)`; we may assume that `Δ₀` contains the formula `y = z`
  obtain ⟨Δ₀, N₀, r, hr⟩ := hT.exists_forall_not_dividesInside hc φ k
  let Δ₁ := insert (eqSequenceFormula L m) Δ₀
  let N₁ := max N₀ (k + 1)
  -- the length `N` of the tuples that protect, and the formula `ψ(z; y)`
  obtain ⟨N, hN⟩ := P0103.exists_forall_pattern.{max u v} r
  obtain ⟨δ, hδ⟩ := φ.exists_forall_realize_iff_dividesInside.{u, v, max u v} Δ₁ N₁ k (Fin (N * m))
  obtain ⟨R, hR⟩ := Formula.exists_forall_dividesWith_of_iff (φ := φ) (k := k) (𝕄 := 𝕄) (Δ := Δ₁)
    (N := N₁) (ψ := δ.not) (by omega) fun z b => by rw [Formula.realize_not, hδ]
  -- the number of tuples that a pattern for `ψ(z; y)` cannot have
  obtain ⟨d, hd⟩ := hT.exists_forall_not_isSetsPattern (𝕄 := 𝕄) (κ := κ) (φ := δ.not) (k := R)
  obtain ⟨q, hq⟩ := hN d
  unfold HasStrongULCFSFor
  by_contra! hcontra
  -- the pattern: the entries of the tuples `cᵢ`, and the tuples `b_S`
  let χ : L.Formula ((Fin d × Fin (N * m)) ⊕ (Set (Fin d) × Fin m)) :=
    Formula.iInf fun p : {p : Set (Fin d) × Fin d // p.2 ∉ p.1} =>
      δ.not.relabel (Sum.elim (fun l => .inl (p.1.2, l)) fun l => .inr (p.1.1, l))
  have hrange {M : Type (max u v)} (x : (Fin d × Fin (N * m)) ⊕ (Set (Fin d) × Fin m) → M)
      (S : Set (Fin d)) :
      range (x ∘ fun p : S × Fin (N * m) => .inl (p.1.1, p.2)) =
        entries (fun i l => x (.inl (i, l))) S := by
    ext y
    simp [entries]
  obtain ⟨x, hx, hdiv⟩ := exists_forall_dividesWith (φ := φ) (k := k) hc (𝕄 := 𝕄) (κ := κ) χ
    (fun S l => .inr (S, l)) (fun S (p : S × Fin (N * m)) => .inl (p.1.1, p.2)) fun Δ N' => by
      obtain ⟨M, _, _, _, B, a, hB⟩ := hcontra Δ (max N' (max q 1)) (by omega)
      -- the set of the parameters of the formulas in the type
      let A := {b : Fin m → M // b ∈ B ∧ φ.Realize (Sum.elim a b)}
      have : Finite A := .of_injective (fun b => (⟨b.1, b.2.1⟩ : B)) fun b b' h =>
        Subtype.ext (congrArg (fun x : B => x.1) h)
      -- for every small subset `C` of `A` some formula in the type divides over `C`
      have hbad (C : Finset A) : ∃ b : A, C.card ≤ q → φ.DividesInside Δ N' k b.1
          (tupleEntries (Subtype.val '' (C : Set A))) univ := by
        by_cases hC : C.card ≤ q
        · obtain ⟨b, hb, hφ, hdiv⟩ := hB (C.map ⟨Subtype.val, Subtype.val_injective⟩)
            (fun b hb => by
              obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hb
              exact c.2.1) (by rw [Finset.card_map]; omega)
          refine ⟨⟨b, hb, hφ⟩, fun _ => ?_⟩
          simpa using hdiv.mono Subset.rfl (le_max_left _ _) Subset.rfl Subset.rfl
        · obtain ⟨b, hb, hφ, -⟩ := hB ∅ (Finset.empty_subset _) (by simp)
          exact ⟨⟨b, hb, hφ⟩, fun h => absurd h hC⟩
      choose bad hbad using hbad
      have : Nonempty A := ⟨bad ∅⟩
      -- the tuples `c i` and the sets `C S`
      let P (b : A) (D : Set A) : Prop :=
        ¬ φ.DividesInside Δ₁ N₁ k b.1 (tupleEntries (Subtype.val '' D)) univ
      obtain ⟨c, C, hC⟩ := hq (A := A) (P := P)
        (fun b D D' hD h h' => h (h'.mono Subset.rfl le_rfl
          (tupleEntries_mono (image_mono hD)) Subset.rfl))
        (fun b D hb => Formula.not_dividesInside_of_mem (C := tupleEntries (Subtype.val '' D)) b.2.2
          (Finset.mem_insert_self _ _) (by omega) (fun l => ⟨b.1, mem_image_of_mem _ hb, l, rfl⟩) _)
        (fun e he => by
          obtain ⟨i, hi⟩ := hr M (fun i => (e i).1) ⟨a, fun i => (e i).2.2⟩
          refine ⟨i, fun h => hi ?_⟩
          rw [image_image, tupleEntries_image] at h
          exact h.mono (Finset.subset_insert _ _) (le_max_left _ _) Subset.rfl Subset.rfl) bad
      -- the entries of the tuple `c i`, as one tuple
      let z (i : Fin d) (l : Fin (N * m)) : M :=
        (c i (finProdFinEquiv.symm l).1).1 (finProdFinEquiv.symm l).2
      have hz (i : Fin d) : range (z i) = tupleEntries (Subtype.val '' range (c i)) := by
        ext y
        constructor
        · rintro ⟨l, rfl⟩
          exact ⟨_, mem_image_of_mem _ ⟨_, rfl⟩, _, rfl⟩
        · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, l, rfl⟩
          exact ⟨finProdFinEquiv (j, l), by simp only [z, _root_.Equiv.symm_apply_apply]⟩
      refine ⟨M, inferInstance, inferInstance, inferInstance,
        Sum.elim (fun p => z p.1 p.2) fun p => (bad (C p.1)).1 p.2, ?_, fun S => ?_⟩
      · refine Formula.realize_iInf.2 fun ⟨⟨S, i⟩, hi⟩ => ?_
        rw [Formula.realize_relabel, Sum.comp_elim]
        refine Formula.realize_not.2 fun h => (hC S).2.2 i hi ?_
        rw [← hz]
        exact (hδ M (z i) _).1 h
      · rw [hrange]
        refine (hbad (C S) (hC S).1).mono Subset.rfl le_rfl ?_ Subset.rfl
        rintro _ ⟨i, hi, l, rfl⟩
        exact ⟨_, mem_image_of_mem _ ((hC S).2.1 i hi ⟨(finProdFinEquiv.symm l).1, rfl⟩), _, rfl⟩
  refine hd (fun i l => x (.inl (i, l))) (fun K l => x (.inr (Kᶜ, l))) fun K => ⟨fun j hj => ?_, ?_⟩
  · have := Formula.realize_iInf.1 hx ⟨(Kᶜ, j), fun h => h hj⟩
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  · have := hdiv Kᶜ
    rw [hrange] at this
    exact hR this

end FirstOrder.Language
