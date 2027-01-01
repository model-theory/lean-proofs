module

public import Formalized.P0153.Nip
public import TauCeti.ModelTheory.BackAndForth.Equivalence
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range

/-!
# P0153: types of bounded quantifier rank have codes

Let `C` be a monadically dependent class of structures in a finite relational language. This file
shows that a type of quantifier rank `r` over a finite set `A ⊆ M`, where `M ∈ C`, can be coded by a
tuple of elements of `A` whose length does not depend on `M` and `A` (`P0153.exists_codes`).

## Types of quantifier rank `r`

Let `a₁, …, a_n` be elements of a structure `M`. We say that two tuples `v` and `w` of elements of
`M` *have the same type of quantifier rank `r`* over these elements (`P0153.SameType r a v w`) if
the tuples `a v` and `a w` are equivalent at level `r` of the back-and-forth game
(`TauCeti.BFEquiv`). For `r = 0` this means that they satisfy the same atomic formulas, and for
`r + 1` that for every `x` there is a `y`, and for every `y` an `x`, such that `v x` and `w y` have
the same type of quantifier rank `r`. Such tuples satisfy the same formulas of quantifier rank at
most `r` with parameters among the `a_i`. In the proof we use only the game, and no formulas with
parameters.

## Codes

The statement is as follows. There are finitely many properties `E i (v; z)` of a `k`-tuple `v` and
a `d`-tuple `z`, each of which is defined by one formula with one additional unary predicate for the
set `A`, such that in all structures `M ∈ C` and for all finite nonempty sets `A`

* every `v` has a *code*, that is, an index `i` and a tuple `z` of elements of `A` such that
  `E i (v; z)` is true;
* if `(i, z)` is a code of `v`, then it is a code of `w` if and only if `v` and `w` have the same
  type.

An equivalence relation with these two properties *has codes* (`P0153.HasCodes`).

* If `Φ (v; y)` is a uniform property, then the relation "`Φ (v; y)` and `Φ (w; y)` are equivalent
  for all tuples `y` of elements of `A`" has codes (`P0153.HasCodes.of_traces`). Indeed, `Φ` has
  bounded VC-dimension (`P0153.Uniform.tame`), and so a set of the form `{y | Φ (v; y)}` is
  described on a finite set by boundedly many bits and boundedly many points of the set
  (`P0153.exists_decode`). The bits are the index `i`, and the points are the tuple `z`.
* Finite conjunctions of relations with codes have codes (`P0153.HasCodes.and`,
  `P0153.HasCodes.forall_finite`).
* The relation `SameType r a` has codes by induction on `r` (`P0153.hasCodes_sameType`). For `r = 0`
  we use the atomic formulas `Φ (v; y)`; there are only finitely many of them because the language
  is finite. For `r + 1` we use the codes `E i` for `k + 1` variables and rank `r`, and the
  properties `Φ i (v; z) = ∃ x, E i (v x; z)`. The tuples `z` with `Φ i (v; z)` are the codes of the
  types of the tuples `v x`. So these properties determine which types of the form `v x` exist, and
  this determines the type of `v` of quantifier rank `r + 1`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0153

variable {L : Language.{u, v}} {C : Set (CategoryTheory.Bundled.{w} L.Structure)} {k : ℕ}

/-! ### Equivalence relations with codes -/

/-- For every structure `M` and every finite sequence `a` of elements of `M` let `S M n a` be an
equivalence relation between `k`-tuples. These relations **have codes** in the class `C` if there
are finitely many uniform properties `E i (v; z)`, with one colour for the set `A` of the elements
`a i`, such that the following holds for all `M ∈ C` and all nonempty sequences `a`. Every `v` has a
code, that is, an index `i` and a tuple `z` of elements of `A` with `E i (v; z)`; and if `(i, z)` is
a code of `v`, then `(i, z)` is a code of `w` if and only if `v` and `w` are equivalent. -/
def HasCodes (C : Set (CategoryTheory.Bundled.{w} L.Structure))
    (S : ∀ (M : Type w) [L.Structure M] (n : ℕ), (Fin n → M) → (Fin k → M) → (Fin k → M) → Prop) :
    Prop :=
  ∃ (I : Type) (_ : Finite I) (δ : Type) (_ : Finite δ) (E : I → Rel.{u, v, w} L Unit (Fin k ⊕ δ)),
    (∀ i, Uniform (E i)) ∧ ∀ M ∈ C, ∀ (n : ℕ), 0 < n → ∀ a : Fin n → M,
      (∀ v, ∃ i, ∃ z : δ → M, (∀ j, z j ∈ Set.range a) ∧
        E i M (fun _ => Set.range a) (Sum.elim v z)) ∧
      ∀ v w i, ∀ z : δ → M, (∀ j, z j ∈ Set.range a) →
        E i M (fun _ => Set.range a) (Sum.elim v z) →
          (E i M (fun _ => Set.range a) (Sum.elim w z) ↔ S M n a v w)

namespace HasCodes

variable {S T : ∀ (M : Type w) [L.Structure M] (n : ℕ),
  (Fin n → M) → (Fin k → M) → (Fin k → M) → Prop}

/-- Relations that agree in the structures of the class have codes together. -/
theorem congr (h : HasCodes C S)
    (hST : ∀ M ∈ C, ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → M) v w, S M n a v w ↔ T M n a v w) :
    HasCodes C T := by
  obtain ⟨I, hI, δ, hδ, E, hE, h⟩ := h
  refine ⟨I, hI, δ, hδ, E, hE, fun M hM n hn a => ⟨(h M hM n hn a).1, fun v w i z hz hv => ?_⟩⟩
  exact ((h M hM n hn a).2 v w i z hz hv).trans (hST M hM n hn a v w)

/-- The conjunction of two relations with codes has codes. -/
theorem and (hS : HasCodes C S) (hT : HasCodes C T) :
    HasCodes C fun M _ n a v w => S M n a v w ∧ T M n a v w := by
  obtain ⟨I, _, δ, _, E, hE, h⟩ := hS
  obtain ⟨I', _, δ', _, E', hE', h'⟩ := hT
  refine ⟨I × I', inferInstance, δ ⊕ δ', inferInstance, fun i M _ σ x =>
    E i.1 M σ (x ∘ Sum.map id Sum.inl) ∧ E' i.2 M σ (x ∘ Sum.map id Sum.inr),
    fun i => ((hE i.1).relabel _).and ((hE' i.2).relabel _),
    fun M hM n hn a => ⟨fun v => ?_, fun v w i z hz hv => ?_⟩⟩
  · obtain ⟨i, z, hz, hi⟩ := (h M hM n hn a).1 v
    obtain ⟨i', z', hz', hi'⟩ := (h' M hM n hn a).1 v
    refine ⟨(i, i'), Sum.elim z z', ?_, ?_, ?_⟩
    · rintro (j | j)
      exacts [hz j, hz' j]
    · simpa [Sum.elim_comp_map] using hi
    · simpa [Sum.elim_comp_map] using hi'
  · simp only [Sum.elim_comp_map, Function.comp_id] at hv ⊢
    exact and_congr ((h M hM n hn a).2 v w _ _ (fun j => hz _) hv.1)
      ((h' M hM n hn a).2 v w _ _ (fun j => hz _) hv.2)

/-- The conjunction of finitely many relations with codes has codes. -/
theorem forall_finite {J : Type*} [Finite J] {S : J → ∀ (M : Type w) [L.Structure M] (n : ℕ),
    (Fin n → M) → (Fin k → M) → (Fin k → M) → Prop} (h : ∀ p, HasCodes C (S p)) :
    HasCodes C fun M _ n a v w => ∀ p, S p M n a v w := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  choose I _ δ _ E hE h using fun t => h (e.symm t)
  refine ⟨∀ t, I t, inferInstance, Σ t, δ t, inferInstance, fun i M _ σ x =>
    ∀ t, E t (i t) M σ (x ∘ Sum.map id (Sigma.mk t)),
    fun i => .forall_finite fun t => (hE t (i t)).relabel _,
    fun M hM n hn a => ⟨fun v => ?_, fun v w i z hz hv => ?_⟩⟩
  · choose i z hz hi using fun t => (h t M hM n hn a).1 v
    exact ⟨i, fun j => z j.1 j.2, fun j => hz j.1 j.2, fun t => by
      rw [Sum.elim_comp_map]; exact hi t⟩
  · simp only [Sum.elim_comp_map, Function.comp_id] at hv ⊢
    rw [← e.symm.forall_congr_right]
    exact forall_congr' fun t => (h t M hM n hn a).2 v w _ _ (fun j => hz _) (hv t)

/-- **Traces have codes.** Let `Φ (v; y)` be a uniform property of a `k`-tuple `v` and a finite
tuple `y`, with one colour for the set `A` of the elements `a i`. The relation "`Φ (v; y)` if and
only if `Φ (w; y)`, for all tuples `y` of elements of `A`" between `v` and `w` has codes in every
monadically dependent class. -/
theorem of_traces (hC : MonadicallyDependent C) {ρ : Type} [Finite ρ]
    {Φ : Rel.{u, v, w} L Unit (Fin k ⊕ ρ)} (hΦ : Uniform Φ) :
    HasCodes C fun M _ n (a : Fin n → M) v w => ∀ y : ρ → M, (∀ r, y r ∈ Set.range a) →
      (Φ M (fun _ => Set.range a) (Sum.elim v y) ↔ Φ M (fun _ => Set.range a) (Sum.elim w y)) := by
  obtain ⟨d, hd⟩ := hΦ.tame hC
  obtain ⟨k₀, K₀, hdec⟩ := exists_decode d
  refine ⟨Fin k₀ → Fin K₀ → Bool, inferInstance, Fin k₀ × Fin K₀ × ρ, inferInstance,
    fun b M _ σ x => ∀ y : ρ → M, (∀ r, y r ∈ σ ()) → (Φ M σ (Sum.elim (x ∘ Sum.inl) y) ↔
      decode (fun v y => Φ M σ (Sum.elim v y)) b (fun i j r => x (Sum.inr (i, j, r))) y),
    fun b => ?_, fun M hM n hn a => ⟨fun v => ?_, fun v w b z hz hv => ?_⟩⟩
  · refine .forall_tuple (P := fun M _ σ x => (∀ r, x (Sum.inr r) ∈ σ ()) →
      (Φ M σ (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr)) ↔
        decode (fun v y => Φ M σ (Sum.elim v y)) b (fun i j r => x (Sum.inl (Sum.inr (i, j, r))))
          (x ∘ Sum.inr))) ?_
    refine (Uniform.forall_finite fun r => .colour _ _).imp (.iff ?_ ?_)
    · exact (hΦ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).congr fun M _ σ x => by
        rw [Sum.comp_elim]
    · exact (Uniform.decode (γ := Empty) (α := Fin k) (ρ := ρ)
        (R := fun M _ σ _ v y => Φ M σ (Sum.elim v y))
        ((hΦ.relabel (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).congr fun M _ σ x => by
          rw [Sum.comp_elim]) b).relabel
          (Sum.elim (Sum.elim Empty.elim Sum.inr) (Sum.inl ∘ Sum.inr))
  · obtain ⟨b, z, hz, h⟩ := hdec _ (hd M hM fun _ => Set.range a) {y | ∀ r, y r ∈ Set.range a}
      (Set.Finite.pi' fun _ => Set.finite_range a) ⟨fun _ => a ⟨0, hn⟩, fun _ => ⟨_, rfl⟩⟩ v
    exact ⟨b, fun t => z t.1 t.2.1 t.2.2, fun t => hz t.1 t.2.1 t.2.2, h⟩
  · exact forall₂_congr fun y hy => (iff_congr Iff.rfl (hv y hy).symm).trans Iff.comm

end HasCodes

/-! ### Types of bounded quantifier rank -/

/-- The tuples `v` and `w` have the same type of quantifier rank `r` over the elements `a i`. This
is expressed by the back-and-forth game: the tuples `a v` and `a w` are equivalent at level `r`. -/
def SameType [L.IsRelational] {M : Type w} [L.Structure M] {n k : ℕ} (r : ℕ) (a : Fin n → M)
    (v w : Fin k → M) : Prop :=
  TauCeti.BFEquiv (L := L) (r : Ordinal.{0}) (n + k) (Fin.append a v) (Fin.append a w)

/-- Let `Q` be a property of `l`-tuples. It has the same value for corresponding `l`-tuples of
entries of `a v` and of `a w` if and only if it has the same value for corresponding `l`-tuples of
entries of `v y` and of `w y`, for all `l`-tuples `y` of elements of the sequence `a`. The point is
that the length of `v y` does not depend on the length `n` of `a`. -/
theorem forall_append_comp_iff {M : Type*} {n l : ℕ} (hn : 0 < n) (a : Fin n → M) (v w : Fin k → M)
    (Q : (Fin l → M) → Prop) :
    (∀ f : Fin l → Fin (n + k), Q (Fin.append a v ∘ f) ↔ Q (Fin.append a w ∘ f)) ↔
      ∀ (p : Fin l → Fin k ⊕ Fin l) (y : Fin l → M), (∀ t, y t ∈ Set.range a) →
        (Q (Sum.elim v y ∘ p) ↔ Q (Sum.elim w y ∘ p)) := by
  constructor
  · intro h p y hy
    choose s hs using hy
    have key (v : Fin k → M) : Sum.elim v y ∘ p =
        Fin.append a v ∘ fun t => (p t).elim (Fin.natAdd n) (Fin.castAdd k ∘ s) := by
      ext t
      rcases h : p t with j | j <;> simp [h, hs]
    rw [key, key]
    exact h _
  · intro h f
    have key (v : Fin k → M) : Fin.append a v ∘ f =
        Sum.elim v (fun t => Fin.addCases a (fun _ => a ⟨0, hn⟩) (f t)) ∘
          fun t => Fin.addCases (fun _ => Sum.inr t) Sum.inl (f t) := by
      ext t
      simp only [Function.comp_apply]
      induction h : f t using Fin.addCases <;> simp [h]
    rw [key, key]
    refine h _ _ fun t => ?_
    generalize f t = i
    induction i using Fin.addCases <;> simp

variable [L.IsRelational]

/-- Two tuples have the same type of quantifier rank `0` over the elements `a i` if and only if they
satisfy the same equations and the same relations with parameters among these elements. An equation
is given by a map `p` that says which two of the entries of `v y` are equal, where `y` is a pair of
parameters. A relation is given by a relation symbol `R` and by a map `p` that says to which entries
of `v y` the symbol is applied, where `y` has as many entries as `R` has arguments. -/
theorem sameType_zero_iff {M : Type w} [L.Structure M] {n : ℕ} (hn : 0 < n) (a : Fin n → M)
    (v w : Fin k → M) : SameType (L := L) 0 a v w ↔
      (∀ (p : Fin 2 → Fin k ⊕ Fin 2) (y : Fin 2 → M), (∀ t, y t ∈ Set.range a) →
        (Sum.elim v y (p 0) = Sum.elim v y (p 1) ↔ Sum.elim w y (p 0) = Sum.elim w y (p 1))) ∧
      ∀ (p : Σ R : (Σ l, L.Relations l), Fin R.1 → Fin k ⊕ Fin R.1) (y : Fin p.1.1 → M),
        (∀ t, y t ∈ Set.range a) →
          (RelMap p.1.2 (Sum.elim v y ∘ p.2) ↔ RelMap p.1.2 (Sum.elim w y ∘ p.2)) := by
  rw [SameType, Nat.cast_zero, TauCeti.BFEquiv.zero, TauCeti.sameAtomicType_iff]
  refine and_congr ?_ ?_
  · refine Iff.trans ?_ (forall_append_comp_iff hn a v w fun s : Fin 2 → M => s 0 = s 1)
    exact ⟨fun h f => h _ _, fun h i j => h ![i, j]⟩
  · refine ⟨fun h p => (forall_append_comp_iff hn a v w _).1 (h p.1.2) p.2, fun h l R => ?_⟩
    exact (forall_append_comp_iff hn a v w _).2 fun p => h ⟨⟨l, R⟩, p⟩

/-- The type of quantifier rank `r + 1` of `v` is determined by the type of quantifier rank `r` of
`v` and by the types of quantifier rank `r` of the tuples `v x`. -/
theorem sameType_succ_iff {M : Type w} [L.Structure M] {n : ℕ} (r : ℕ) (a : Fin n → M)
    (v w : Fin k → M) : SameType (L := L) (r + 1) a v w ↔
      SameType (L := L) r a v w ∧
      (∀ x, ∃ y, SameType (L := L) r a (Fin.snoc v x : Fin (k + 1) → M) (Fin.snoc w y)) ∧
      ∀ y, ∃ x, SameType (L := L) r a (Fin.snoc v x : Fin (k + 1) → M) (Fin.snoc w y) := by
  simp only [SameType, Nat.cast_succ, TauCeti.BFEquiv.add_one, Fin.append_snoc]
  rfl

variable [Finite (Σ n, L.Relations n)]

variable (k) in
/-- Types of quantifier rank `r` have codes in every monadically dependent class. -/
theorem hasCodes_sameType (hC : MonadicallyDependent C) (r : ℕ) :
    HasCodes (k := k) C fun _ _ _ a v w => SameType (L := L) r a v w := by
  induction r generalizing k with
  | zero =>
    refine HasCodes.congr (HasCodes.and
      (HasCodes.forall_finite fun p : Fin 2 → Fin k ⊕ Fin 2 =>
        HasCodes.of_traces hC (Uniform.eq (p 0) (p 1)))
      (HasCodes.forall_finite fun p : Σ R : (Σ l, L.Relations l), Fin R.1 → Fin k ⊕ Fin R.1 =>
        HasCodes.of_traces hC (Uniform.rel p.1.2 p.2))) fun M _ n hn a v w => ?_
    exact (sameType_zero_iff hn a v w).symm
  | succ r ih =>
    -- `E i` are the codes for `k + 1` variables and rank `r`.
    obtain ⟨I, _, δ, _, E, hE, h⟩ := ih (k + 1)
    refine HasCodes.congr ((ih k).and (HasCodes.forall_finite fun i : I =>
      HasCodes.of_traces hC (ρ := δ) (Φ := fun M _ σ x =>
        ∃ u, E i M σ (Sum.elim (Fin.snoc (x ∘ Sum.inl) u) (x ∘ Sum.inr))) ?_))
      fun M hM n hn a v w => ?_
    · refine .exists_elem (((hE i).relabel (Sum.elim
        (Fin.snoc (Sum.inl ∘ Sum.inl) (Sum.inr ())) (Sum.inl ∘ Sum.inr))).congr fun M _ σ x => ?_)
      rw [Sum.comp_elim, Fin.comp_snoc]
      rfl
    · rw [sameType_succ_iff]
      refine and_congr Iff.rfl ?_
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      obtain ⟨h₁, h₂⟩ := h M hM n hn a
      constructor
      · intro hvw
        -- A code of `v x` is also a code of `w y` for some `y`.
        have key (v w : Fin k → M) (hvw : ∀ (i : I) (y : δ → M), (∀ r, y r ∈ Set.range a) →
            ((∃ u, E i M (fun _ => Set.range a) (Sum.elim (Fin.snoc v u) y)) →
              ∃ u, E i M (fun _ => Set.range a) (Sum.elim (Fin.snoc w u) y))) (x : M) :
            ∃ y, SameType (L := L) r a (Fin.snoc v x : Fin (k + 1) → M) (Fin.snoc w y) := by
          obtain ⟨i, z, hz, hi⟩ := h₁ (Fin.snoc v x)
          obtain ⟨y, hy⟩ := hvw i z hz ⟨x, hi⟩
          exact ⟨y, (h₂ _ _ i z hz hi).1 hy⟩
        exact ⟨key v w fun i y hy => (hvw i y hy).1, fun y =>
          (key w v (fun i y hy => (hvw i y hy).2) y).imp fun x hx => hx.symm⟩
      · rintro ⟨hf, hb⟩ i z hz
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨y, hy⟩ := hf x
          exact ⟨y, (h₂ _ _ i z hz hx).2 hy⟩
        · rintro ⟨y, hy⟩
          obtain ⟨x, hx⟩ := hb y
          exact ⟨x, (h₂ _ _ i z hz hy).2 hx.symm⟩

/-- **Codes for types.** Let `C` be a monadically dependent class of structures in a finite
relational language, and let `k` and `r` be natural numbers. There are finitely many uniform
properties `E i (v; z)` of a `k`-tuple `v` and a `d`-tuple `z`, with one colour for a finite set
`A`, such that the following holds for all `M ∈ C` and all finite nonempty sets `A = {a₁, …, a_n}`
of elements of `M`.

* For every `v` there are an index `i` and a tuple `z` of elements of `A` such that `E i (v; z)`.
* If `E i (v; z)` is true, where `z` is a tuple of elements of `A`, then `E i (w; z)` is true if and
  only if `v` and `w` have the same type of quantifier rank `r` over `A`. -/
theorem exists_codes (hC : MonadicallyDependent C) (k r : ℕ) :
    ∃ (I : Type) (_ : Finite I) (d : ℕ) (E : I → Rel.{u, v, w} L Unit (Fin k ⊕ Fin d)),
      (∀ i, Uniform (E i)) ∧ ∀ M ∈ C, ∀ (n : ℕ), 0 < n → ∀ a : Fin n → M,
        (∀ v, ∃ i, ∃ z : Fin d → M, (∀ j, z j ∈ Set.range a) ∧
          E i M (fun _ => Set.range a) (Sum.elim v z)) ∧
        ∀ v w i, ∀ z : Fin d → M, (∀ j, z j ∈ Set.range a) →
          E i M (fun _ => Set.range a) (Sum.elim v z) →
            (E i M (fun _ => Set.range a) (Sum.elim w z) ↔ SameType (L := L) r a v w) := by
  obtain ⟨I, hI, δ, _, E, hE, h⟩ := hasCodes_sameType k hC r
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin δ
  refine ⟨I, hI, d, fun i M _ σ x => E i M σ (x ∘ Sum.map id e), fun i => (hE i).relabel _,
    fun M hM n hn a => ⟨fun v => ?_, fun v w i z hz hv => ?_⟩⟩
  · obtain ⟨i, z, hz, hi⟩ := (h M hM n hn a).1 v
    refine ⟨i, z ∘ e.symm, fun j => hz _, ?_⟩
    simpa only [Sum.elim_comp_map, Function.comp_id, Function.comp_assoc, e.symm_comp_self] using hi
  · simp only [Sum.elim_comp_map, Function.comp_id] at hv ⊢
    exact (h M hM n hn a).2 v w i _ (fun j => hz _) hv

end P0153
