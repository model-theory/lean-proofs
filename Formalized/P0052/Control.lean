module

public import Formalized.P0052.Boundary
public import Formalized.P0052.Eliminate
public import Formalized.P0052.FiniteOrbit
public import Formalized.P0052.LimitLists
public import Formalized.P0052.Lists
import Formalized.P0052.Balls
import Formalized.P0052.ReducedBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# P0052: control by finitely many balls

This file contains the main model-theoretic step of the proof. Let `𝕄` be a monster model in which
the definable families of subsets of `𝕄` have uniform representations by balls
(`P0052.HasUniformBalls`). We consider a definable family of subsets of a power `ω → 𝕄` that depends
on a point `u` of `𝕄` and on a tuple `a`, and that has at most `p` members for all `u` and `a`. The
main result is `P0052.exists_isControl`. It gives a definable family `δ` of balls and, for every `a`
and every point `i` of `ω → 𝕄`, a set of at most `m` balls. These sets control the traces of the
members of the family on small sets (`P0052.IsControl`), and they are uniformly definable in `a` and
`i`.

## The proof

For a tuple `s` of points of `ω → 𝕄`, the set of all `u` for which more than `k` members of the
family have a given trace on `s` is definable, uniformly in `a` and `s` (`P0052.patternSet`). If we
enumerate the members of the family for `u` by a list `f u`, then these sets are the sets
`level f S β k` (`P0052.patternSet_eq_level`). So there are a definable family `δ` of balls and a
number `n` such that all these sets are sums of at most `n` balls modulo two.

We fix `a`. By `P0052.exists_countable_boundary_subset`, every ball in the boundary for a small set
`S` belongs to a countable set of balls that is preserved by the automorphisms that fix `a` and some
element `i` of `S`. Hence the ball satisfies a formula with the parameters `a` and `i` that
describes only finitely many balls (`P0052.exists_mem_controlSet`). The balls in the boundary for
`S` determine the traces on `S`. So finitely many formulas of this kind are enough to control the
traces on the given set `S` (`P0052.exists_controls`). This is a definable condition on `a` and the
elements of `S`. By compactness, finitely many formulas are enough for all `a` and `S`.

In the paper the sets of balls are chosen such that they contain all balls in the boundary. Here we
only ask that they control the traces, because it is easier to see that this condition is definable,
and nothing else is needed later.
-/

@[expose] public section

open Set Cardinal FirstOrder

namespace P0052

universe u v w

section Definable

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {ε ω α K N : Type}
  {E : (ε → M) → M → (α → M) → Prop} {χ : (ω → M) → (ε → M) → M → (α → M) → Prop}
  {δ : (K → M) → Set M}

/-! ### Patterns -/

/-- Let `s` be a tuple of `r` points of `ω → M`. The set of all `u` for which more than `k` members
of the family `familyOf E χ u a` contain exactly those points of `s` for which `b` holds. -/
def patternSet (E : (ε → M) → M → (α → M) → Prop) (χ : (ω → M) → (ε → M) → M → (α → M) → Prop)
    {r : ℕ} (b : Fin r → Prop) (k : ℕ) (a : α → M) (s : Fin r × ω → M) : Set M :=
  {u | ∃ e : Fin (k + 1) × ε → M, (∀ l, E (fun x => e (l, x)) u a) ∧
    (∀ l l', (∀ i, χ i (fun x => e (l, x)) u a ↔ χ i (fun x => e (l', x)) u a) → l = l') ∧
    ∀ l j, χ (fun x => s (j, x)) (fun x => e (l, x)) u a ↔ b j}

theorem definable_patternSet [Finite ε] [Finite ω] [Finite α]
    (hE : L.DefinableMap M fun x : (ε → M) × M × (α → M) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap M fun x : (ω → M) × (ε → M) × M × (α → M) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2) {r : ℕ} (b : Fin r → Prop) (k : ℕ) :
    L.DefinableMap M fun x : (α → M) × (Fin r × ω → M) => patternSet E χ b k x.1 x.2 := by
  unfold patternSet
  fun_prop

/-- The points of `patternSet E χ b k a s`, described by the members of the family. -/
theorem mem_patternSet {r : ℕ} {b : Fin r → Prop} {k : ℕ} {a : α → M} {s : Fin r × ω → M} {u : M} :
    u ∈ patternSet E χ b k a s ↔ ∃ Z : Fin (k + 1) → Set (ω → M), Function.Injective Z ∧
      ∀ l, Z l ∈ familyOf E χ u a ∧ ∀ j, (fun x => s (j, x)) ∈ Z l ↔ b j := by
  constructor
  · rintro ⟨e, he, hne, hb⟩
    exact ⟨fun l => {i | χ i (fun x => e (l, x)) u a}, fun l l' h => hne l l' (Set.ext_iff.1 h),
      fun l => ⟨⟨_, he l, rfl⟩, hb l⟩⟩
  · rintro ⟨Z, hZ, h⟩
    choose e he using fun l => (h l).1
    refine ⟨fun x => e x.1 x.2, fun l => (he l).1, fun l l' hl => hZ ?_, fun l j => ?_⟩
    · rw [← (he l).2, ← (he l').2]
      exact Set.ext hl
    · rw [← (h l).2 j, ← (he l).2]
      rfl

/-- Suppose that the lists `f u` enumerate the families `familyOf E χ u a`. If the tuple `s` runs
through the elements of the set `S`, then the patterns on `s` are the traces on `S`. -/
theorem patternSet_eq_level {q : ℕ} {a : α → M} {f : M → Fin q → Set (ω → M)}
    (hf : ∀ u, Enumerates (f u) (familyOf E χ u a)) {S β : Finset (ω → M)} (hβ : β ⊆ S)
    (hne : β.Nonempty) {r : ℕ} {s : Fin r × ω → M} (hs : range (fun j x => s (j, x)) = S) (k : ℕ) :
    patternSet E χ (fun j => (fun x => s (j, x)) ∈ β) k a s = level f S β k := by
  ext u
  rw [mem_patternSet, level, mem_ofPred_eq, (hf u).lt_traceCount_iff hβ hne]
  refine exists_congr fun Z => and_congr_right fun _ => forall_congr' fun l =>
    and_congr_right fun _ => ?_
  simp only [← Finset.mem_coe (s := S), ← hs, forall_mem_range]

/-! ### Definable sets of balls -/

/-- The set of all `c` with the property `P` for which `δ c` is not empty, provided that there are
at most `m` such sets `δ c`. Otherwise the empty set. -/
def fewMembers (δ : (K → M) → Set M) (P : (K → M) → Prop) (m : ℕ) : Set (K → M) :=
  {c | (P c ∧ (δ c).Nonempty) ∧ ∀ d : Fin (m + 1) × K → M,
    (∀ l, P (fun x => d (l, x)) ∧ (δ fun x => d (l, x)).Nonempty) →
      ∃ l l', l ≠ l' ∧ (δ fun x => d (l, x)) = δ fun x => d (l', x)}

/-- There are at most `m` sets `δ c` with `c ∈ fewMembers δ P m`. -/
theorem encard_image_fewMembers_le (P : (K → M) → Prop) (m : ℕ) :
    (δ '' fewMembers δ P m).encard ≤ m := by
  by_contra! h
  obtain ⟨t, ht, htm⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have hfin : t.Finite := finite_of_encard_eq_coe (k := m + 1) (by exact_mod_cast htm)
  lift t to Finset (Set M) using hfin
  have htm' : t.card = m + 1 := by exact_mod_cast (encard_coe_eq_coe_finsetCard t).symm.trans htm
  let e := (t.equivFinOfCardEq htm').symm
  choose c hc hδc using fun l => ht (e l).2
  obtain ⟨l, l', hl, h⟩ := (hc 0).2 (fun x => c x.1 x.2) fun l => (hc l).1
  exact hl (e.injective (Subtype.ext (by rw [← hδc, ← hδc]; exact h)))

/-- Suppose that the property `P` describes exactly `m` sets `δ c`. Then `fewMembers δ P m` contains
all `c` with the property `P` for which `δ c` is not empty. -/
theorem mem_fewMembers {P : (K → M) → Prop} (hfin : (δ '' {c | P c}).Finite) {c : K → M}
    (hc : P c) (hne : (δ c).Nonempty) : c ∈ fewMembers δ P (δ '' {c | P c}).ncard := by
  refine ⟨⟨hc, hne⟩, fun d hd => ?_⟩
  by_contra! hcon
  have := hfin.to_subtype
  have hinj : Function.Injective
      fun l => (⟨δ fun x => d (l, x), _, (hd l).1, rfl⟩ : δ '' {c | P c}) := fun l l' h =>
    by_contra fun hl => hcon l l' hl (congrArg Subtype.val h)
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, Nat.card_coe_set_eq] at this
  exact Nat.not_succ_le_self _ this

/-- Let `Ψ` be a finite set of pairs that consist of a formula `ψ` and a number `m`. This is the set
of all `c` such that `δ c` is the whole structure, or `c` satisfies one of the formulas `ψ` with the
parameters `p`, `a` and `i`, where `δ c` is not empty and `ψ` describes at most `m` nonempty sets
`δ c`. -/
def controlSet (δ : (K → M) → Set M) (p : N → M)
    (Ψ : Finset (L.Formula (K ⊕ N ⊕ (α ⊕ ω)) × ℕ)) (a : α → M) (i : ω → M) : Set (K → M) :=
  {c | δ c = Set.univ ∨ ∃ ψ : Ψ,
    c ∈ fewMembers δ (fun c => ψ.1.1.Realize (Sum.elim c (Sum.elim p (Sum.elim a i)))) ψ.1.2}

section ControlSet

variable {p : N → M} {Ψ Ψ' : Finset (L.Formula (K ⊕ N ⊕ (α ⊕ ω)) × ℕ)} {a : α → M} {i : ω → M}

theorem definable_controlSet [Finite K] [Finite N] [Finite α] [Finite ω] (hδ : L.DefinableMap M δ)
    (p : N → M) (Ψ : Finset (L.Formula (K ⊕ N ⊕ (α ⊕ ω)) × ℕ)) :
    L.DefinableMap M fun x : (α → M) × (ω → M) => controlSet δ p Ψ x.1 x.2 := by
  simp only [controlSet, fewMembers, eq_univ_iff_forall]
  fun_prop

theorem controlSet_mono (h : Ψ ⊆ Ψ') : controlSet δ p Ψ a i ⊆ controlSet δ p Ψ' a i :=
  fun _ hc => hc.imp_right fun ⟨ψ, hψ⟩ => ⟨⟨ψ, h ψ.2⟩, hψ⟩

theorem nonempty_of_mem_controlSet [Nonempty M] {c : K → M} (hc : c ∈ controlSet δ p Ψ a i) :
    (δ c).Nonempty := by
  obtain hc | ⟨ψ, hψ⟩ := hc
  · exact hc ▸ univ_nonempty
  · exact hψ.1.2

/-- For fixed `Ψ`, the number of the sets `δ c` with `c ∈ controlSet δ p Ψ a i` is bounded. -/
theorem encard_image_controlSet_le :
    (δ '' controlSet δ p Ψ a i).encard ≤ (1 + ∑ ψ ∈ Ψ, ψ.2 : ℕ) := by
  let P (ψ : L.Formula (K ⊕ N ⊕ (α ⊕ ω)) × ℕ) (c : K → M) : Prop :=
    ψ.1.Realize (Sum.elim c (Sum.elim p (Sum.elim a i)))
  have hsub : δ '' controlSet δ p Ψ a i ⊆ {Set.univ} ∪ ⋃ ψ ∈ Ψ, δ '' fewMembers δ (P ψ) ψ.2 := by
    rintro _ ⟨c, hc | ⟨ψ, hψ⟩, rfl⟩
    · exact .inl hc
    · exact .inr (mem_iUnion₂.2 ⟨ψ, ψ.2, c, hψ, rfl⟩)
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [encard_singleton, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  gcongr
  exact (Finset.set_encard_biUnion_le Ψ _).trans
    (Finset.sum_le_sum fun ψ _ => encard_image_fewMembers_le (P ψ) ψ.2)

end ControlSet

/-! ### Control of the traces on a tuple -/

/-- Let `θ i` be a set of tuples for every point `i` of `ω → M`, and let `s` be a tuple of such
points. The condition says that two points `u` and `u'` that lie in the same sets `δ c` for all
`c ∈ θ (s l)` and all `l` show the same nonempty traces on `s`: for every member of the family for
`u` that contains some `s l`, there is a member of the family for `u'` that contains the same
`s l`. -/
def Controls (E : (ε → M) → M → (α → M) → Prop) (χ : (ω → M) → (ε → M) → M → (α → M) → Prop)
    (δ : (K → M) → Set M) (θ : (ω → M) → Set (K → M)) (a : α → M) {r : ℕ} (s : Fin r × ω → M) :
    Prop :=
  ∀ u u', (∀ l, ∀ c ∈ θ fun x => s (l, x), u ∈ δ c ↔ u' ∈ δ c) →
    ∀ e, E e u a → (∃ l, χ (fun x => s (l, x)) e u a) →
      ∃ e', E e' u' a ∧ ∀ l, χ (fun x => s (l, x)) e' u' a ↔ χ (fun x => s (l, x)) e u a

theorem Controls.mono {θ θ' : (ω → M) → Set (K → M)} {a : α → M} {r : ℕ} {s : Fin r × ω → M}
    (h : Controls E χ δ θ a s) (hθ : ∀ i, θ i ⊆ θ' i) : Controls E χ δ θ' a s :=
  fun u u' huu' => h u u' fun l c hc => huu' l c (hθ _ hc)

theorem definable_controls [Finite K] [Finite ε] [Finite α] [Finite ω]
    (hE : L.DefinableMap M fun x : (ε → M) × M × (α → M) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap M fun x : (ω → M) × (ε → M) × M × (α → M) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2) (hδ : L.DefinableMap M δ) {θ : (α → M) → (ω → M) → Set (K → M)}
    (hθ : L.DefinableMap M fun x : (α → M) × (ω → M) => θ x.1 x.2) (r : ℕ) :
    L.DefinableMap M fun x : α ⊕ Fin r × ω → M =>
      Controls E χ δ (θ fun y => x (.inl y)) (fun y => x (.inl y)) fun y => x (.inr y) := by
  unfold Controls
  fun_prop

/-! ### Automorphisms -/

section Automorphisms

variable {A : Set M} (σ : M ≃[L] M) (hσ : ∀ x ∈ A, σ x = x)

include hσ

/-- An automorphism that fixes the parameters of the definable family `δ` permutes the balls. -/
theorem image_mem_balls_iff
    (hδ : A.Definable L {w : K ⊕ Unit → M | w (.inr ()) ∈ δ (w ∘ .inl)}) (B : Set M) :
    σ '' B ∈ balls δ ↔ B ∈ balls δ := by
  have key (σ : M ≃[L] M) (hσ : ∀ x ∈ A, σ x = x) {B : Set M} (hB : B ∈ balls δ) :
      σ '' B ∈ balls δ := by
    obtain ⟨hne, c, rfl⟩ := hB
    refine ⟨hne.image σ, σ ∘ c, ?_⟩
    ext u
    obtain ⟨u, rfl⟩ := σ.surjective u
    rw [σ.injective.mem_set_image]
    exact hδ.equiv_comp_mem_iff σ hσ (Sum.elim c fun _ => u)
  refine ⟨fun h => ?_, key σ hσ⟩
  have := key σ.symm (σ.symm_apply_eq_self hσ) h
  rwa [image_image, funext fun x => σ.symm_apply_apply x, image_id'] at this

/-- An automorphism that fixes the parameters and the tuple `a` maps the family for `u` to the
family for the image of `u`. -/
theorem familyOf_equiv_apply
    (hE : A.Definable L {w : ε ⊕ Unit ⊕ α → M |
      E (w ∘ .inl) (w (.inr (.inl ()))) (w ∘ .inr ∘ .inr)})
    (hχ : A.Definable L {w : ω ⊕ ε ⊕ Unit ⊕ α → M |
      χ (w ∘ .inl) (w ∘ .inr ∘ .inl) (w (.inr (.inr (.inl ())))) (w ∘ .inr ∘ .inr ∘ .inr)})
    {a : α → M} (ha : σ ∘ a = a) (u : M) :
    familyOf E χ (σ u) a =
      ((Equiv.piCongrRight fun _ : ω => σ.toEquiv) '' ·) '' familyOf E χ u a := by
  have hE' (e : ε → M) : E (σ ∘ e) (σ u) a ↔ E e u a := by
    have : E (σ ∘ e) (σ u) (σ ∘ a) ↔ E e u a :=
      hE.equiv_comp_mem_iff σ hσ (Sum.elim e (Sum.elim (fun _ => u) a))
    rwa [ha] at this
  have hχ' (e : ε → M) : (Equiv.piCongrRight fun _ : ω => σ.toEquiv) '' {i | χ i e u a} =
      {i | χ i (σ ∘ e) (σ u) a} := by
    ext i
    obtain ⟨i, rfl⟩ := (Equiv.piCongrRight fun _ : ω => σ.toEquiv).surjective i
    rw [(Equiv.piCongrRight fun _ : ω => σ.toEquiv).injective.mem_set_image]
    have : χ (σ ∘ i) (σ ∘ e) (σ u) (σ ∘ a) ↔ χ i e u a :=
      hχ.equiv_comp_mem_iff σ hσ (Sum.elim i (Sum.elim e (Sum.elim (fun _ => u) a)))
    rw [ha] at this
    exact this.symm
  ext Z
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨e, rfl⟩ : ∃ e', σ ∘ e' = e := ⟨σ.symm ∘ e, funext fun x => σ.apply_symm_apply (e x)⟩
    exact ⟨_, ⟨e, (hE' e).1 he, rfl⟩, hχ' e⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨σ ∘ e, (hE' e).2 he, (hχ' e).symm⟩

end Automorphisms

end Definable

/-! ### Finitely many formulas for a given tuple -/

variable {L : Language.{u, v}} {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)} [L.Structure 𝕄]

section Boundary

variable {ε ω α K N : Type} [Finite ω] [Finite α] [Finite K] [Finite N]
  {E : (ε → 𝕄) → 𝕄 → (α → 𝕄) → Prop} {χ : (ω → 𝕄) → (ε → 𝕄) → 𝕄 → (α → 𝕄) → Prop}
  {δ : (K → 𝕄) → Set 𝕄}
  (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) {p : N → 𝕄}
  (hδ : (range p).Definable L {w : K ⊕ Unit → 𝕄 | w (.inr ()) ∈ δ (w ∘ .inl)})
  (hE : (range p).Definable L {w : ε ⊕ Unit ⊕ α → 𝕄 |
    E (w ∘ .inl) (w (.inr (.inl ()))) (w ∘ .inr ∘ .inr)})
  (hχ : (range p).Definable L {w : ω ⊕ ε ⊕ Unit ⊕ α → 𝕄 |
    χ (w ∘ .inl) (w ∘ .inr ∘ .inl) (w (.inr (.inr (.inl ())))) (w ∘ .inr ∘ .inr ∘ .inr)})
  (h𝓑 : IsBallFamily (balls δ)) {a : α → 𝕄} {q n : ℕ} {f : 𝕄 → Fin q → Set (ω → 𝕄)}
  (hf : ∀ u, Enumerates (f u) (familyOf E χ u a)) (hrep : HasLevelReps (balls δ) f n)

include h𝕄 hκ hδ hE hχ h𝓑 hf hrep

/-- For every ball in the boundary for the set `S` there are an element `i` of `S` and a formula
such that the ball belongs to the finite set of balls that the formula describes for the parameters
`a` and `i`. -/
theorem exists_mem_controlSet {S : Finset (ω → 𝕄)} (hS : S.card ≤ 2 ^ q) {B : Set 𝕄}
    (hB : B ∈ boundary (balls δ) f n S) :
    ∃ i ∈ S, ∃ ψ : L.Formula (K ⊕ N ⊕ (α ⊕ ω)) × ℕ, B ∈ δ '' controlSet δ p {ψ} a i := by
  obtain ⟨C, hC𝓑, hC, hSC, hinv⟩ := exists_countable_boundary_subset h𝓑 hrep
    (K := 2 ^ 2 ^ q * (q * reducedBound n)) fun S hS => (encard_boundary_le h𝓑 f n S).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hS)))
  obtain ⟨i, hi, hBi⟩ := mem_iUnion₂.1 (hSC S hS hB)
  obtain ⟨hne, c, rfl⟩ := hC𝓑 i hBi
  -- the automorphisms that fix `a` and `i` preserve the countable set `C i`
  have horb (σ : 𝕄 ≃[L] 𝕄) (hσp : ∀ x, σ (p x) = p x)
      (hσ : ∀ x, σ (Sum.elim a i x) = Sum.elim a i x) : σ '' δ c ∈ C i := by
    have hσp' : ∀ x ∈ range p, σ x = x := forall_mem_range.2 hσp
    have := hinv σ.toEquiv (Equiv.piCongrRight fun _ : ω => σ.toEquiv)
      (image_mem_balls_iff σ hσp' hδ) (fun u => (hf u).exists_perm _
        (familyOf_equiv_apply σ hσp' hE hχ (funext fun x => hσ (.inl x)) u ▸ hf (σ u))) i
    rw [show (Equiv.piCongrRight fun _ : ω => σ.toEquiv) i = i from
      funext fun x => hσ (.inr x)] at this
    rw [this]
    exact mem_image_of_mem _ hBi
  obtain ⟨ψ, hψ, hfin⟩ := exists_formula_finite_image h𝕄 hκ hδ (hC i) horb
  exact ⟨i, hi, (ψ, _), c, .inr ⟨⟨_, Finset.mem_singleton_self _⟩, mem_fewMembers hfin hψ hne⟩, rfl⟩

/-- For given `a` and a given tuple `s` of at most `2 ^ q` points, finitely many formulas are enough
to control the traces on `s`. -/
theorem exists_controls (hq : 0 < q) {r : ℕ} (hr : r ≤ 2 ^ q) (s : Fin r × ω → 𝕄) :
    ∃ Ψ : Finset (L.Formula (K ⊕ N ⊕ (α ⊕ ω)) × ℕ), Controls E χ δ (controlSet δ p Ψ a) a s := by
  classical
  let S : Finset (ω → 𝕄) := Finset.univ.image fun l x => s (l, x)
  have hs (l) : (fun x => s (l, x)) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hS : S.card ≤ 2 ^ q := (Finset.card_image_le.trans (by simp)).trans hr
  -- choose a formula for each of the finitely many balls in the boundary
  have := (finite_of_encard_le_coe (encard_boundary_le h𝓑 f n S)).fintype
  choose i hi ψ c hc hcB using fun B : boundary (balls δ) f n S =>
    exists_mem_controlSet h𝕄 hκ hδ hE hχ h𝓑 hf hrep hS B.2
  refine ⟨Finset.univ.image ψ, fun u u' huu' e he ⟨l, hl⟩ => ?_⟩
  -- the trace of the given member of the family, and a reduced representation of the set of all
  -- points for which this trace occurs
  let β : Finset (ω → 𝕄) := S.filter fun i => χ i e u a
  have hβS : β ⊆ S := Finset.filter_subset _ _
  have hβ : β.Nonempty := ⟨_, Finset.mem_filter.2 ⟨hs l, hl⟩⟩
  obtain ⟨R, hR𝓑, hR, hRn⟩ := hrep S hS β hβS hβ 0 hq
  obtain ⟨R', hR'R, hR', hred⟩ := exists_isReduced_subset R
  -- the points `u` and `u'` lie in the same members of this representation
  have hmem (B) (hB : B ∈ R') : u ∈ B ↔ u' ∈ B := by
    let B' : boundary (balls δ) f n S := ⟨B, β, hβS, hβ, 0, hq, R',
      (Finset.coe_subset.2 hR'R).trans hR𝓑, hR'.trans hR, hred,
      (Finset.card_le_card hR'R).trans hRn, hB⟩
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (hi B')
    have := huu' l (c B') (hl ▸ controlSet_mono (Finset.singleton_subset_iff.2
      (Finset.mem_image_of_mem ψ (Finset.mem_univ B'))) (hc B'))
    rwa [hcB] at this
  have hu : u ∈ level f S β 0 := ((hf u).lt_traceCount_iff hβS hβ 0).2
    ⟨fun _ => {i | χ i e u a}, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨⟨e, he, rfl⟩, fun i hi => (Finset.mem_filter.trans (and_iff_right hi)).symm⟩⟩
  have hu' : u' ∈ level f S β 0 := by
    rw [← hR, ← hR'] at hu ⊢
    simpa only [oddSet, mem_ofPred_eq, Finset.filter_congr hmem] using hu
  obtain ⟨Z, -, hZ⟩ := ((hf u').lt_traceCount_iff hβS hβ 0).1 hu'
  obtain ⟨⟨e', he', hZe⟩, hZ⟩ := hZ 0
  refine ⟨e', he', fun l => ?_⟩
  have := hZ _ (hs l)
  rw [← hZe, Finset.mem_filter] at this
  exact this.trans (and_iff_right (hs l))

end Boundary

/-! ### Compactness -/

/-- There are fewer than `κ` finite sets of pairs that consist of a formula and a number, if `κ` is
uncountable and larger than the language. -/
theorem mk_finset_formula_lt (hκ : ℵ₀ < κ) (hL : L.card < κ) (J : Type) [Finite J] :
    #(Finset (L.Formula J × ℕ)) < κ := by
  have hφ : #(L.Formula J) < κ := by
    refine (mk_le_of_injective (β := Σ k, L.BoundedFormula J k) (f := fun φ => ⟨0, φ⟩)
      fun φ ψ h => eq_of_heq (Sigma.mk.inj h).2).trans_lt (Language.BoundedFormula.card_le.trans_lt
        (max_lt hκ (add_lt_of_lt hκ.le ?_ (by simpa using hL))))
    exact (lift_lt_aleph0.2 (mk_lt_aleph0 J)).trans hκ
  have : Infinite (L.Formula J × ℕ) := Prod.infinite_of_right
  rw [mk_finset_of_infinite, mk_prod, lift_uzero, mk_nat, lift_aleph0]
  exact mul_lt_of_lt hκ.le hφ hκ

/-- **Control by finitely many balls.** Let a definable family of subsets of a power of `𝕄` depend
on a point `u` and a tuple `a`, and let the members of the family for `u` and `a` be enumerated by a
list `f a u` of length `p + 1`. Then there are a definable family `δ` of balls and, uniformly
definable in `a` and `i`, sets of at most `m` balls that control the traces of the entries of these
lists on small sets. -/
theorem exists_isControl (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hB : HasUniformBalls L 𝕄) {ε ω α : Type} [Finite ε] [Finite ω] [Finite α]
    {E : (ε → 𝕄) → 𝕄 → (α → 𝕄) → Prop} {χ : (ω → 𝕄) → (ε → 𝕄) → 𝕄 → (α → 𝕄) → Prop}
    (hE : L.DefinableMap 𝕄 fun x : (ε → 𝕄) × 𝕄 × (α → 𝕄) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap 𝕄 fun x : (ω → 𝕄) × (ε → 𝕄) × 𝕄 × (α → 𝕄) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2)
    {p : ℕ} {f : (α → 𝕄) → 𝕄 → Fin (p + 1) → Set (ω → 𝕄)}
    (hf : ∀ a u, Enumerates (f a u) (familyOf E χ u a)) :
    ∃ (K : Type) (_ : Finite K) (δ : (K → 𝕄) → Set 𝕄)
      (θ : (α → 𝕄) → (ω → 𝕄) → Set (K → 𝕄)) (m : ℕ),
      L.DefinableMap 𝕄 δ ∧ (L.DefinableMap 𝕄 fun x : (α → 𝕄) × (ω → 𝕄) => θ x.1 x.2) ∧
      IsBallFamily (balls δ) ∧ ∀ a, IsControl (balls δ) (f a) m fun i => δ '' θ a i := by
  classical
  -- uniform representations of the sets `level (f a) S β k`
  obtain ⟨K, _, δ, n, hδ, h𝓑, hrep⟩ := hB (ι := (Fin (2 ^ (p + 1)) → Prop) × Fin (p + 1))
    (α := α ⊕ Fin (2 ^ (p + 1)) × ω)
    (fun x v => patternSet E χ x.1 x.2 (fun y => v (.inl y)) fun y => v (.inr y))
    fun x => (definable_patternSet hE hχ x.1 x.2).comp
      (g := fun v : α ⊕ Fin (2 ^ (p + 1)) × ω → 𝕄 => (fun y => v (.inl y), fun y => v (.inr y)))
      (by fun_prop)
  have hlevel (a : α → 𝕄) : HasLevelReps (balls δ) (f a) n := fun S hS β hβS hβ k hk => by
    obtain ⟨s, hs⟩ := exists_tuple_range_eq (.inl (hβ.mono hβS)) hS
    obtain ⟨R, hR⟩ := hrep (fun j => s j ∈ β, ⟨k, hk⟩) (Sum.elim a fun y => s y.1 y.2)
    exact ⟨R, hR.1, hR.2.1.trans
      (patternSet_eq_level (s := fun y => s y.1 y.2) (hf a) hβS hβ hs k), hR.2.2⟩
  -- the parameters that occur in the definitions of `δ`, `E` and `χ`
  obtain ⟨A₁, hA₁, hδA⟩ := Language.DefinableMap.exists_finite_definable (L := L)
    (P := fun w : K ⊕ Unit → 𝕄 => w (.inr ()) ∈ δ (w ∘ .inl)) (by unfold Function.comp; fun_prop)
  obtain ⟨A₂, hA₂, hEA⟩ := Language.DefinableMap.exists_finite_definable (L := L)
    (P := fun w : ε ⊕ Unit ⊕ α → 𝕄 => E (w ∘ .inl) (w (.inr (.inl ()))) (w ∘ .inr ∘ .inr))
    (by unfold Function.comp; fun_prop)
  obtain ⟨A₃, hA₃, hχA⟩ := Language.DefinableMap.exists_finite_definable (L := L)
    (P := fun w : ω ⊕ ε ⊕ Unit ⊕ α → 𝕄 =>
      χ (w ∘ .inl) (w ∘ .inr ∘ .inl) (w (.inr (.inr (.inl ())))) (w ∘ .inr ∘ .inr ∘ .inr))
    (by unfold Function.comp; fun_prop)
  obtain ⟨N, p₀, -, hp₀⟩ := (hA₁.union (hA₂.union hA₃)).fin_param
  replace hδA := hδA.mono (subset_union_left.trans hp₀.superset)
  replace hEA := hEA.mono ((subset_union_left.trans subset_union_right).trans hp₀.superset)
  replace hχA := hχA.mono ((subset_union_right.trans subset_union_right).trans hp₀.superset)
  -- finitely many formulas are enough for all `a` and all tuples `s`
  obtain ⟨t, ht⟩ := h𝕄.isSaturated.exists_finset_forall_exists hκ.le
    (mk_finset_formula_lt hκ hL (K ⊕ Fin N ⊕ (α ⊕ ω)))
    (fun Ψ => definable_controls hE hχ hδ (definable_controlSet hδ p₀ Ψ) (2 * (p + 1) - 1))
    fun x => exists_controls h𝕄 hκ hδA hEA hχA h𝓑 (hf _) (hlevel _) p.succ_pos
      (two_mul_sub_one_le_two_pow _) _
  have hΨ (a : α → 𝕄) (s : Fin (2 * (p + 1) - 1) × ω → 𝕄) :
      Controls E χ δ (controlSet δ p₀ (t.biUnion id) a) a s := by
    obtain ⟨Ψ, hΨ, h⟩ := ht (Sum.elim a s)
    exact h.mono fun i => controlSet_mono (Finset.subset_biUnion_of_mem id hΨ)
  have : Nonempty 𝕄 := nonempty_iff_univ_nonempty.2 (h𝓑.nonempty _ h𝓑.univ_mem)
  refine ⟨K, inferInstance, δ, controlSet δ p₀ (t.biUnion id), _, hδ, definable_controlSet hδ p₀ _,
    h𝓑, fun a => ⟨?_, fun i => ?_, fun i => encard_image_controlSet_le, fun S hS u u' huu' j => ?_⟩⟩
  · rintro i _ ⟨c, hc, rfl⟩
    exact ⟨nonempty_of_mem_controlSet hc, c, rfl⟩
  · obtain ⟨-, c, hc⟩ := h𝓑.univ_mem
    exact ⟨c, .inl hc, hc⟩
  · by_cases hne : ∃ i ∈ S, i ∈ f a u j
    · -- the entry `f a u j` is a member of the family for `u`
      obtain ⟨i, hi, hij⟩ := hne
      obtain ⟨s, hs⟩ := exists_tuple_range_eq (.inl ⟨i, hi⟩) hS
      have hs' (l) : s l ∈ S := Finset.mem_coe.1 (hs ▸ mem_range_self l)
      obtain ⟨l, rfl⟩ : i ∈ range s := hs ▸ hi
      obtain ⟨e, he, hej⟩ := (hf a u).mem j ⟨_, hij⟩
      rw [← hej] at hij ⊢
      obtain ⟨e', he', h⟩ := hΨ a (fun y => s y.1 y.2) u u'
        (fun l c hc => huu' (s l) (hs' l) _ ⟨c, hc, rfl⟩) e he ⟨l, hij⟩
      obtain ⟨j', hj', -⟩ := (hf a u').existsUnique _ ⟨e', he', rfl⟩ ⟨s l, (h l).2 hij⟩
      refine ⟨j', fun i hi => ?_⟩
      obtain ⟨l, rfl⟩ : i ∈ range s := hs ▸ hi
      rw [hj']
      exact (h l).symm
    · -- the trace is empty, and the list for `u'` has an empty entry
      obtain ⟨j', hj'⟩ := (hf a u').exists_eq_empty
      refine ⟨j', fun i hi => iff_of_false (fun h => hne ⟨i, hi, h⟩) ?_⟩
      rw [hj']
      exact notMem_empty i

end P0052
