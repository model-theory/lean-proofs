module

public import Formalized.P0128.Limits
public import Formalized.P0128.LimitsSorts
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.SetTheory.Cardinal.ENat
import Formalized.P0128.LimitsExistence
import Formalized.P0128.Pseudofinite
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# P0128: generic alternating maps to spaces of finite and of infinite dimension

Let `K` be a finite field, let `r ≥ 1`, and let `w` be a number with `1 ≤ w ≤ ∞`. Let
`T = P0128.sortsTheory K r w` be the theory of all generic alternating maps `C : V^(r+1) → W` for
which `W` has dimension `w`, that is, the set of all sentences that are true in all of them. Here
`w = ∞` means that the dimension is infinite. In the paper the number of variables is `k = r + 1`.

**Theorem** (`P0128.main_limits`, Theorem 7.1 of the paper).
1. `T` is finitely axiomatizable if and only if `r = 1`, that is `k = 2`, and `2 ≤ w < ∞`.
2. `T` is pseudofinite if and only if `r = 1` and `w = 1`.

**The notions.**
* The definition of "generic" is `P0128.IsGenericMap`.
* The structure `(V, W, C)` has two sorts. It is explained in `Formalized.P0128.LimitsSorts` how it
  is coded in Mathlib. For `w < ∞` the paper regards `V` with the `w` components of `C` as a
  structure with one sort. For these structures the theorem is `P0128.main_limits_finite` in
  `Formalized.P0128.Limits`. Here `W` is a sort for all `w`, so no basis of `W` is given.
* The dimension of `W` is a number in `ℕ∞`, namely `Cardinal.toENat (Module.rank K W)`. It is `∞` if
  and only if `W` is infinite, and it is `n` if and only if `W` has `|K|^n` elements
  (`P0128.toENat_rank_eq_top_iff`, `P0128.toENat_rank_eq_natCast_iff`).
* *Finitely axiomatizable* (`P0128.IsFinitelyAxiomatizable`) means that finitely many sentences have
  the same consequences, and *pseudofinite* (`P0128.IsPseudofiniteTheory`) means that every
  consequence is true in some finite structure. The consequences of `T` are the sentences in `T`
  (`P0128.sortsTheory_models_iff`).
* The spaces `V` and `W` lie in the lowest universe. The language is finite, so by the theorem of
  Löwenheim and Skolem this is no restriction. The theory has a model for all `r` and `w`
  (`P0128.exists_model_sortsTheory`).

**The proof** is similar to the one in `Formalized.P0128.Limits`. The sentence `φ_d`
(`P0128.sortsApprox K r w d`) says that the structure is isomorphic to `(V, W, C)` for an
alternating map `C`, that `(G_d)` is true, that `V` has at least `d` elements, and that `W` has
`|K|^w` elements or, for `w = ∞`, at least `d` elements. The models of `T` are the generic maps
(`P0128.model_sortsTheory_iff`), and they are the structures in which all `φ_d` are true. By
compactness every sentence in `T` follows from one of the `φ_d`. So for `w = ∞` the theory is not
finitely axiomatizable: a generic map to a large finite space `W` satisfies `φ_d`.
-/

@[expose] public noncomputable section

namespace P0128

open FirstOrder Language Structure Cardinal Module

variable {K : Type} {r : ℕ}

/-! ### The sentences for genericity and for the number of elements -/

section Sentences

variable [Field K] [Finite K] {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

variable (K r) in
/-- The sentence says: for all injective linear maps `a` from the finite space `E` to `V` and all
alternating maps `δ : E^r → W` there is an `x` in `V` with `C(x, a(c₁), …, a(c_r)) = δ(c₁, …, c_r)`
for all `cᵢ` in `E`. The map `a` is given by a tuple of elements that is indexed by `E`, and `δ` is
given by a tuple of elements that is indexed by `E^r`. -/
def sortsGenericSentence (E : Type) [AddCommGroup E] [Module K E] [Finite E] :
    (sortsLang K r).Sentence :=
  let a (e : E) : (sortsLang K r).Term (Empty ⊕ (E ⊕ (Fin r → E))) := .var (.inr (.inl e))
  let δ (c : Fin r → E) : (sortsLang K r).Term (Empty ⊕ (E ⊕ (Fin r → E))) := .var (.inr (.inr c))
  Formula.iAlls (E ⊕ (Fin r → E)) (
    ((Formula.iInf fun e : E => sortEq true (a e)) ⊓
      (Formula.iInf fun q : E × E => (a (q.1 + q.2)).equal (termAdd true (a q.1) (a q.2))) ⊓
      (Formula.iInf fun q : K × E => (a (q.1 • q.2)).equal (termSmul true q.1 (a q.2))) ⊓
      (Formula.iInf fun q : {q : E × E // q.1 ≠ q.2} => ∼((a q.1.1).equal (a q.1.2))) ⊓
      (Formula.iInf fun c : Fin r → E => sortEq false (δ c)) ⊓
      (Formula.iInf fun q : (Fin r → E) × Fin r × E × E =>
        (δ (Function.update q.1 q.2.1 (q.2.2.1 + q.2.2.2))).equal
          (termAdd false (δ (Function.update q.1 q.2.1 q.2.2.1))
            (δ (Function.update q.1 q.2.1 q.2.2.2)))) ⊓
      (Formula.iInf fun q : (Fin r → E) × Fin r × K × E =>
        (δ (Function.update q.1 q.2.1 (q.2.2.1 • q.2.2.2))).equal
          (termSmul false q.2.2.1 (δ (Function.update q.1 q.2.1 q.2.2.2)))) ⊓
      (Formula.iInf fun q : {q : (Fin r → E) × Fin r × Fin r //
          q.1 q.2.1 = q.1 q.2.2 ∧ q.2.1 ≠ q.2.2} =>
        (δ q.1.1).equal (termZero false))).imp
    (Formula.iExs Unit (sortEq true (.var (.inr ())) ⊓ Formula.iInf fun c : Fin r → E =>
      (termMap (Fin.cons (.var (.inr ())) fun j => .var (.inl (.inr (.inl (c j)))))).equal
        (.var (.inl (.inr (.inr c)))))))

/-- What this sentence says. -/
theorem realize_sortsGenericSentence (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (E : Type) [AddCommGroup E]
    [Module K E] [Finite E] :
    letI := sortsStructure C
    (V ⊕ W) ⊨ sortsGenericSentence K r E ↔ ∀ a : E →ₗ[K] V, Function.Injective a →
      ∀ δ : E [⋀^Fin r]→ₗ[K] W, ∃ x : V, ∀ c : Fin r → E, C (Fin.cons x (a ∘ c)) = δ c := by
  let _ := sortsStructure C
  have hz₂ : opZero K r false = (.inr 0 : V ⊕ W) := rfl
  have ha₁ (x y : V ⊕ W) : opAdd K r true x y = .inl (toFirst x + toFirst y) := rfl
  have ha₂ (x y : V ⊕ W) : opAdd K r false x y = .inr (toSecond x + toSecond y) := rfl
  have hs₁ c (x : V ⊕ W) : opSmul K r true c x = .inl (c • toFirst x) := rfl
  have hs₂ c (x : V ⊕ W) : opSmul K r false c x = .inr (c • toSecond x) := rfl
  have hm (x : Fin (r + 1) → V ⊕ W) : opMap K r x = .inr (C fun i => toFirst (x i)) := rfl
  have hi₁ (x : V ⊕ W) : InSort K r true x ↔ x.isLeft := iff_true_right rfl
  have hi₂ (x : V ⊕ W) : InSort K r false x ↔ ¬ x.isLeft := iff_false_right (by simp)
  refine Formula.realize_iAlls.trans ?_
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_equal, realize_sortEq, realize_termZero,
    realize_termAdd, realize_termSmul, realize_termMap, realize_termCons, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Subtype.forall, Prod.forall, and_assoc, hz₂, ha₁, ha₂, hs₁, hs₂, hm,
    hi₁, hi₂]
  constructor
  · intro H a ha δ
    obtain ⟨x, hx, hx'⟩ := H (Sum.elim (fun e => .inl (a e)) fun c => .inr (δ c))
      ⟨fun _ => rfl, fun _ _ => by simp, fun _ _ => by simp,
        fun e e' hne => by simpa using ha.ne hne, fun _ => by simp, fun c j e e' => by simp,
        fun c j k e => by simp, fun c p q h => by simp [δ.map_eq_zero_of_eq c h.1 h.2]⟩
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 hx
    refine ⟨y, fun c => Eq.trans ?_ (Sum.inr_injective (hx' c))⟩
    rw [hy]
    exact congrArg C (funext (Fin.cases rfl fun _ => rfl))
  · rintro H v ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    let a : E →ₗ[K] V :=
      { toFun := fun e => toFirst (v (.inl e))
        map_add' := fun e e' => by rw [h₂]; rfl
        map_smul' := fun c e => by rw [h₃]; rfl }
    let δ : E [⋀^Fin r]→ₗ[K] W :=
      { toFun := fun c => toSecond (v (.inr c))
        map_update_add' := by
          intro inst c j e e'
          obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
          rw [h₆]
          rfl
        map_update_smul' := by
          intro inst c j k e
          obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
          rw [h₇]
          rfl
        map_eq_zero_of_eq' := fun c p q hc hpq => by rw [h₈ c p q ⟨hc, hpq⟩]; rfl }
    have ha : Function.Injective a := fun e e' he => by
      by_contra hne
      refine h₄ e e' hne ?_
      rw [← inl_toFirst (h₁ e), ← inl_toFirst (h₁ e')]
      exact congrArg _ he
    obtain ⟨x, hx⟩ := H a ha δ
    refine ⟨fun _ => .inl x, rfl, fun c => ?_⟩
    rw [← inr_toSecond (h₅ c)]
    refine congrArg _ (Eq.trans ?_ (hx c))
    exact congrArg C (funext (Fin.cases rfl fun _ => rfl))

variable (K r) in
/-- The sentence says that the sort `b` has at least `n` elements. -/
def sortCardGe (b : Bool) (n : ℕ) : (sortsLang K r).Sentence :=
  Formula.iExs (Fin n) (α := Empty) ((Formula.iInf fun i : Fin n => sortEq b (.var (.inr i))) ⊓
    Formula.iInf fun q : {q : Fin n × Fin n // q.1 ≠ q.2} =>
      ∼((Term.var (.inr q.1.1)).equal (.var (.inr q.1.2))))

omit [Field K] [Finite K] in
theorem realize_sortCardGe {M : Type} [(sortsLang K r).Structure M] (b : Bool) (n : ℕ) :
    M ⊨ sortCardGe K r b n ↔
      ∃ x : Fin n → M, (∀ i, InSort K r b (x i)) ∧ Function.Injective x := by
  refine Formula.realize_iExs.trans (exists_congr fun x => ?_)
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    realize_sortEq, Term.realize_var, Sum.elim_inr, Subtype.forall, Prod.forall]
  exact and_congr_right fun _ => ⟨fun h i j hij => by_contra fun hne => h i j hne hij,
    fun h i j hne => h.ne hne⟩

omit [Finite K] in
/-- The first sort is `V`. -/
theorem realize_sortCardGe_true (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (n : ℕ) :
    letI := sortsStructure C
    (V ⊕ W) ⊨ sortCardGe K r true n ↔ (n : Cardinal) ≤ #V := by
  let _ := sortsStructure C
  rw [realize_sortCardGe, ← mk_fin, le_def]
  have hi (x : V ⊕ W) : InSort K r true x ↔ x.isLeft := iff_true_right rfl
  simp only [hi]
  constructor
  · rintro ⟨x, hx, hx'⟩
    refine ⟨fun i => toFirst (x i), fun i j hij => hx' ?_⟩
    rw [← inl_toFirst (hx i), ← inl_toFirst (hx j)]
    exact congrArg _ hij
  · rintro ⟨f⟩
    exact ⟨fun i => .inl (f i), fun _ => rfl, Sum.inl_injective.comp f.injective⟩

omit [Finite K] in
/-- The second sort is `W`. -/
theorem realize_sortCardGe_false (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (n : ℕ) :
    letI := sortsStructure C
    (V ⊕ W) ⊨ sortCardGe K r false n ↔ (n : Cardinal) ≤ #W := by
  let _ := sortsStructure C
  rw [realize_sortCardGe, ← mk_fin, le_def]
  have hi (x : V ⊕ W) : InSort K r false x ↔ ¬ x.isLeft := iff_false_right (by simp)
  simp only [hi]
  constructor
  · rintro ⟨x, hx, hx'⟩
    refine ⟨fun i => toSecond (x i), fun i j hij => hx' ?_⟩
    rw [← inr_toSecond (hx i), ← inr_toSecond (hx j)]
    exact congrArg _ hij
  · rintro ⟨f⟩
    exact ⟨fun i => .inr (f i), fun _ => by simp, Sum.inr_injective.comp f.injective⟩

/-! ### The dimension of the second space -/

variable (K W) in
/-- The dimension of `W` is `∞` if and only if `W` is infinite. -/
theorem toENat_rank_eq_top_iff : toENat (Module.rank K W) = ⊤ ↔ Infinite W := by
  rw [toENat_eq_top, ← not_lt, rank_lt_aleph0_iff, ← not_finite_iff_infinite]
  exact not_congr ⟨fun _ => Module.finite_of_finite K, fun _ => Module.Finite.of_finite⟩

variable (K W) in
/-- The dimension of `W` is the number `n` if and only if `W` has `|K|^n` elements. -/
theorem toENat_rank_eq_natCast_iff (n : ℕ) :
    toENat (Module.rank K W) = n ↔ #W = (Nat.card K ^ n : ℕ) := by
  rw [toENat_eq_natCast]
  constructor
  · intro h
    have : Module.Finite K W := rank_lt_aleph0_iff.1 (h ▸ natCast_lt_aleph0)
    have : Finite W := Module.finite_of_finite K
    rw [← Nat.cast_card, Module.natCard_eq_pow_finrank (K := K), finrank_eq_of_rank_eq h]
  · intro h
    have : Finite W := mk_lt_aleph0_iff.1 (h ▸ natCast_lt_aleph0)
    have h₁ : Nat.card W = Nat.card K ^ n := by
      rw [← Nat.cast_card] at h
      exact_mod_cast h
    rw [Module.natCard_eq_pow_finrank (K := K)] at h₁
    rw [← finrank_eq_rank, Nat.pow_right_injective Finite.one_lt_card h₁]

variable (K r) in
/-- For `w = ∞` the sentence says that `W` has at least `d` elements. For `w < ∞` it says that `W`
has exactly `|K|^w` elements. -/
def dimSentence (w : ℕ∞) (d : ℕ) : (sortsLang K r).Sentence :=
  if w = ⊤ then sortCardGe K r false d
  else sortCardGe K r false (Nat.card K ^ w.toNat) ⊓
    ∼(sortCardGe K r false (Nat.card K ^ w.toNat + 1))

omit [Finite K] in
theorem realize_dimSentence_top (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (d : ℕ) :
    letI := sortsStructure C
    (V ⊕ W) ⊨ dimSentence K r ⊤ d ↔ (d : Cardinal) ≤ #W := by
  let _ := sortsStructure C
  rw [dimSentence, ite_eq_left rfl]
  exact realize_sortCardGe_false C d

theorem realize_dimSentence_natCast (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (n d : ℕ) :
    letI := sortsStructure C
    (V ⊕ W) ⊨ dimSentence K r n d ↔ toENat (Module.rank K W) = n := by
  let _ := sortsStructure C
  rw [dimSentence, ite_eq_right (ENat.natCast_ne_top n), ENat.toNat_natCast, Sentence.realize_inf,
    toENat_rank_eq_natCast_iff]
  have h₁ := realize_sortCardGe_false C (Nat.card K ^ n)
  have h₂ := realize_sortCardGe_false C (Nat.card K ^ n + 1)
  have h₃ : (V ⊕ W) ⊨ (∼(sortCardGe K r false (Nat.card K ^ n + 1)) : (sortsLang K r).Sentence) ↔
      ¬ (V ⊕ W) ⊨ sortCardGe K r false (Nat.card K ^ n + 1) := Formula.realize_not
  rw [h₃, h₁, h₂, Nat.cast_add, Nat.cast_one, natCast_add_one_le_iff, not_lt, ← le_antisymm_iff,
    eq_comm]

/-- If all these sentences are true, then the dimension of `W` is `w`, and conversely. -/
theorem realize_dimSentence (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (w : ℕ∞) :
    letI := sortsStructure C
    (∀ d, (V ⊕ W) ⊨ dimSentence K r w d) ↔ toENat (Module.rank K W) = w := by
  let _ := sortsStructure C
  induction w with
  | top =>
    refine (forall_congr' fun d => realize_dimSentence_top C d).trans ?_
    rw [← aleph0_le, toENat_rank_eq_top_iff, infinite_iff]
  | coe n =>
    exact (forall_congr' fun d => realize_dimSentence_natCast C n d).trans (forall_const _)

/-! ### The sentences that approximate the theory -/

variable (K r) in
/-- The sentence `φ_d`: the structure is isomorphic to `(V, W, C)` for an alternating map
`C : V^(r+1) → W`; the statement `(G_d)` is true; `V` has at least `d` elements; and the dimension
of `W` is `w`, or, for `w = ∞`, there are at least `d` elements in `W`. -/
def sortsApprox (w : ℕ∞) (d : ℕ) : (sortsLang K r).Sentence :=
  sortsAxiom K r ⊓ (Formula.iInf fun m : Fin (d + 1) => sortsGenericSentence K r (Fin m → K)) ⊓
    sortCardGe K r true d ⊓ dimSentence K r w d

/-- What `φ_d` says about `(V, W, C)`. -/
theorem realize_sortsApprox (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (w : ℕ∞) (d : ℕ) :
    letI := sortsStructure C
    (V ⊕ W) ⊨ sortsApprox K r w d ↔
      GenericUpTo C d ∧ (d : Cardinal) ≤ #V ∧ (V ⊕ W) ⊨ dimSentence K r w d := by
  let _ := sortsStructure C
  have h₁ : (V ⊕ W) ⊨ sortsAxiom K r := (realize_sortsAxiom K r).2 (isSortsModel_sum C)
  have h₂ : (V ⊕ W) ⊨ (Formula.iInf fun m : Fin (d + 1) => sortsGenericSentence K r (Fin m → K)) ↔
      ∀ m : Fin (d + 1), (V ⊕ W) ⊨ sortsGenericSentence K r (Fin m → K) := Formula.realize_iInf
  have h₃ := realize_sortCardGe_true C d
  rw [sortsApprox, Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf, h₂, h₃,
    and_iff_right h₁, genericUpTo_iff, and_assoc]
  refine and_congr_left fun _ => ⟨fun H m hm => ?_, fun H m => ?_⟩
  · exact (realize_sortsGenericSentence C _).1 (H ⟨m, Nat.lt_succ_of_le hm⟩)
  · exact (realize_sortsGenericSentence C _).2 (H m (Nat.le_of_lt_succ m.2))

/-- Every structure in which `φ_d` is true is isomorphic to a structure `(V, W, C)`. -/
theorem exists_of_realize_sortsApprox {M : Type} [(sortsLang K r).Structure M] {w : ℕ∞} {d : ℕ}
    (h : M ⊨ sortsApprox K r w d) :
    ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : AddCommGroup W) (_ : Module K W)
      (C : V [⋀^Fin (r + 1)]→ₗ[K] W),
      letI := sortsStructure C
      Nonempty ((V ⊕ W) ≃[sortsLang K r] M) := by
  rw [sortsApprox, Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf] at h
  exact ((realize_sortsAxiom K r).1 h.1.1.1).exists_equiv

end Sentences

/-! ### The theory -/

section Theory

variable [Field K]

variable (K r) in
/-- **The theory of all generic alternating maps** `C : V^(r+1) → W` for which `W` has dimension
`w`, where `w` is a natural number or `∞`: the set of all sentences that are true in all structures
`(V, W, C)` of this kind. -/
def sortsTheory (w : ℕ∞) : (sortsLang K r).Theory :=
  {φ | ∀ (V W : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] W), IsGenericMap C → toENat (Module.rank K W) = w →
      letI := sortsStructure C
      (V ⊕ W) ⊨ φ}

variable [Finite K] {w : ℕ∞}

/-- The sentences `φ_d` belong to the theory. -/
theorem sortsApprox_mem (w : ℕ∞) (d : ℕ) : sortsApprox K r w d ∈ sortsTheory K r w := by
  intro V W _ _ _ _ C hC hw
  have := hC.infinite
  exact (realize_sortsApprox C w d).2 ⟨(isGenericMap_iff.1 hC).2 d,
    natCast_le_aleph0.trans (aleph0_le_mk V), (realize_dimSentence C w).2 hw d⟩

/-- The structure `(V, W, C)` is a model of the theory if and only if `C` is generic and `W` has
dimension `w`. -/
theorem sum_model_sortsTheory_iff {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (C : V [⋀^Fin (r + 1)]→ₗ[K] W) :
    letI := sortsStructure C
    (V ⊕ W) ⊨ sortsTheory K r w ↔ IsGenericMap C ∧ toENat (Module.rank K W) = w := by
  let _ := sortsStructure C
  constructor
  · intro hM
    have H (d : ℕ) := (realize_sortsApprox C w d).1
      ((Theory.model_iff _).1 hM _ (sortsApprox_mem w d))
    exact ⟨isGenericMap_iff.2 ⟨infinite_iff.2 (aleph0_le.2 fun d => (H d).2.1), fun d => (H d).1⟩,
      (realize_dimSentence C w).1 fun d => (H d).2.2⟩
  · rintro ⟨hC, hw⟩
    exact (Theory.model_iff _).2 fun ψ hψ => hψ V W C hC hw

private theorem model_iff_of_equiv {L : Language.{0, 0}} {M N : Type} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) (T : L.Theory) : M ⊨ T ↔ N ⊨ T := by
  simp only [Theory.model_iff, StrongHomClass.realize_sentence e]

/-- **The models of the theory** are the structures that are isomorphic to `(V, W, C)` for a generic
alternating map `C : V^(r+1) → W` such that `W` has dimension `w`. -/
theorem model_sortsTheory_iff {M : Type} [(sortsLang K r).Structure M] :
    M ⊨ sortsTheory K r w ↔ ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module K V)
      (_ : AddCommGroup W) (_ : Module K W) (C : V [⋀^Fin (r + 1)]→ₗ[K] W),
      IsGenericMap C ∧ toENat (Module.rank K W) = w ∧
        letI := sortsStructure C
        Nonempty ((V ⊕ W) ≃[sortsLang K r] M) := by
  constructor
  · intro hM
    obtain ⟨V, W, _, _, _, _, C, ⟨e⟩⟩ :=
      exists_of_realize_sortsApprox ((Theory.model_iff _).1 hM _ (sortsApprox_mem w 0))
    let _ := sortsStructure C
    have h := (sum_model_sortsTheory_iff C).1 ((model_iff_of_equiv e _).2 hM)
    exact ⟨V, W, _, _, _, _, C, h.1, h.2, ⟨e⟩⟩
  · rintro ⟨V, W, _, _, _, _, C, h₁, h₂, ⟨e⟩⟩
    let _ := sortsStructure C
    exact (model_iff_of_equiv e _).1 ((sum_model_sortsTheory_iff C).2 ⟨h₁, h₂⟩)

/-- A structure in which all sentences `φ_d` are true is a model of the theory. -/
theorem model_sortsTheory_of_forall {M : Type} [(sortsLang K r).Structure M]
    (h : ∀ d, M ⊨ sortsApprox K r w d) : M ⊨ sortsTheory K r w := by
  obtain ⟨V, W, _, _, _, _, C, ⟨e⟩⟩ := exists_of_realize_sortsApprox (h 0)
  let _ := sortsStructure C
  have H (d : ℕ) := (realize_sortsApprox C w d).1 ((StrongHomClass.realize_sentence e _).2 (h d))
  refine (model_iff_of_equiv e _).1 ((sum_model_sortsTheory_iff C).2
    ⟨isGenericMap_iff.2 ⟨infinite_iff.2 (aleph0_le.2 fun d => (H d).2.1), fun d => (H d).1⟩,
      (realize_dimSentence C w).1 fun d => (H d).2.2⟩)

/-- The theory contains all its consequences. -/
theorem sortsTheory_models_iff (ψ : (sortsLang K r).Sentence) :
    sortsTheory K r w ⊨ᵇ ψ ↔ ψ ∈ sortsTheory K r w := by
  refine ⟨fun h V W _ _ _ _ C hC hw => ?_, Theory.models_sentence_of_mem⟩
  let _ := sortsStructure C
  have : (V ⊕ W) ⊨ sortsTheory K r w := (sum_model_sortsTheory_iff C).2 ⟨hC, hw⟩
  have : Nonempty (V ⊕ W) := ⟨.inl 0⟩
  exact h.realize_sentence (V ⊕ W)

variable (K r) in
/-- **There are generic maps** for every number of variables and for every dimension of `W`. So the
theory has a model, and it has a countable one. -/
theorem exists_model_sortsTheory (w : ℕ∞) :
    ∃ (M : Type) (_ : (sortsLang K r).Structure M), Countable M ∧ M ⊨ sortsTheory K r w := by
  induction w with
  | top =>
    obtain ⟨C, hC⟩ := exists_isGenericMap (K := K) (W := ℕ →₀ K) r
    let _ := sortsStructure C
    exact ⟨(ℕ →₀ K) ⊕ (ℕ →₀ K), _, inferInstance, (sum_model_sortsTheory_iff C).2
      ⟨hC, (toENat_rank_eq_top_iff K _).2 inferInstance⟩⟩
  | coe n =>
    obtain ⟨C, hC⟩ := exists_isGenericMap (K := K) (W := Fin n → K) r
    let _ := sortsStructure C
    exact ⟨(ℕ →₀ K) ⊕ (Fin n → K), _, inferInstance, (sum_model_sortsTheory_iff C).2
      ⟨hC, by simp⟩⟩

/-! ### The theorem -/

/-- For `w = ∞` the theory is not finitely axiomatizable: every sentence in it is also true for the
generic maps to a space `W` of large finite dimension (Proposition 7.3). -/
theorem not_isFinitelyAxiomatizable_sortsTheory_top :
    ¬ IsFinitelyAxiomatizable (sortsTheory K r ⊤) := by
  refine not_isFinitelyAxiomatizable (φ := sortsApprox K r ⊤)
    (fun M _ _ => model_sortsTheory_of_forall) fun d => ?_
  obtain ⟨C, hC⟩ := exists_isGenericMap (K := K) (W := Fin d → K) r
  let _ := sortsStructure C
  have hd : d ≤ Nat.card K ^ d := (Nat.lt_pow_self Finite.one_lt_card).le
  refine ⟨(ℕ →₀ K) ⊕ (Fin d → K), _, ⟨.inl 0⟩, fun i hi => (realize_sortsApprox C ⊤ i).2
    ⟨(isGenericMap_iff.1 hC).2 i, natCast_le_aleph0.trans (aleph0_le_mk _),
      (realize_dimSentence_top C i).2 ?_⟩, fun hM => ?_⟩
  · rw [← Nat.cast_card, Nat.cast_le, Nat.card_fun, Nat.card_fin]
    exact hi.trans hd
  · have := (toENat_rank_eq_top_iff K (Fin d → K)).1 ((sum_model_sortsTheory_iff C).1 hM).2
    exact not_finite_iff_infinite.2 this inferInstance

/-- For three or more variables and `1 ≤ w < ∞` the theory is not finitely axiomatizable
(Proposition 7.3). -/
theorem not_isFinitelyAxiomatizable_sortsTheory_natCast (hr : 2 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsFinitelyAxiomatizable (sortsTheory K r n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine not_isFinitelyAxiomatizable (φ := sortsApprox K r n)
    (fun M _ _ => model_sortsTheory_of_forall) fun d => ?_
  obtain ⟨C, hC, hC'⟩ := exists_genericUpTo_not_isGenericMap (K := K) (W := Fin n → K) hr d
  let _ := sortsStructure C
  exact ⟨(ℕ →₀ K) ⊕ (Fin n → K), _, ⟨.inl 0⟩, fun i hi => (realize_sortsApprox C n i).2
    ⟨hC.mono hi, natCast_le_aleph0.trans (aleph0_le_mk _),
      (realize_dimSentence_natCast C n i).2 (by simp)⟩,
    fun hM => hC' ((sum_model_sortsTheory_iff C).1 hM).1⟩

/-- For `(k, w) ≠ (2, 1)` the theory is not pseudofinite (Proposition 7.2). -/
theorem not_isPseudofiniteTheory_sortsTheory (h : 1 ≤ r ∧ 2 ≤ w ∨ 2 ≤ r ∧ 1 ≤ w) :
    ¬ IsPseudofiniteTheory (sortsTheory K r w) := by
  intro H
  let d := max (r + 2) (Nat.card K ^ (2 * r) + 1)
  have hd : Nat.card K ^ (2 * r) < d := Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨M, _, _, _, hM⟩ := H _ (Theory.models_sentence_of_mem (sortsApprox_mem w d))
  obtain ⟨V, W, _, _, _, _, C, ⟨e⟩⟩ := exists_of_realize_sortsApprox hM
  let _ := sortsStructure C
  obtain ⟨hG, hV, hW⟩ := (realize_sortsApprox C w d).1 ((StrongHomClass.realize_sentence e _).2 hM)
  have hfin : Finite (V ⊕ W) := Finite.of_equiv M e.symm.toEquiv
  have : Finite V := Finite.of_injective (Sum.inl : V → V ⊕ W) Sum.inl_injective
  have : Finite W := Finite.of_injective (Sum.inr : W → V ⊕ W) Sum.inr_injective
  -- a space with more than `|K|^(2r)` elements has dimension more than `2r`
  have key (X : Type) [AddCommGroup X] [Module K X] [Finite X] (hX : (d : Cardinal) ≤ #X) :
      2 * r < finrank K X := by
    rw [← Nat.cast_card, Nat.cast_le, Module.natCard_eq_pow_finrank (K := K)] at hX
    exact (Nat.pow_lt_pow_iff_right Finite.one_lt_card).1 (hd.trans_le hX)
  have hw : (1 ≤ r ∧ 2 ≤ finrank K W) ∨ 2 ≤ r ∧ Nontrivial W := by
    induction w with
    | top =>
      have := key W ((realize_dimSentence_top C d).1 hW)
      have hr : 1 ≤ r := by omega
      exact .inl ⟨hr, by omega⟩
    | coe n =>
      have h₁ := finrank_eq_of_rank_eq
        (toENat_eq_natCast.1 ((realize_dimSentence_natCast C n d).1 hW))
      rw [Nat.one_le_cast, Nat.ofNat_le_cast] at h
      refine h.imp (fun h => ⟨h.1, h₁ ▸ h.2⟩) fun h => ⟨h.1, ?_⟩
      exact Module.nontrivial_of_finrank_pos (R := K) (by omega)
  exact ((hG.mono (le_max_left _ _)).finrank_le hw).not_gt (key V hV)

/-- For two variables and `2 ≤ w < ∞` the theory is finitely axiomatizable: one of the sentences
`φ_d` is enough. -/
theorem isFinitelyAxiomatizable_sortsTheory {n : ℕ} (hn : 2 ≤ n) :
    IsFinitelyAxiomatizable (sortsTheory K 1 n) := by
  have key (M : Type) [(sortsLang K 1).Structure M] :
      M ⊨ sortsApprox K 1 n n ↔ M ⊨ sortsTheory K 1 n := by
    refine ⟨fun hM => ?_, fun hM => (Theory.model_iff _).1 hM _ (sortsApprox_mem _ n)⟩
    obtain ⟨V, W, _, _, _, _, C, ⟨e⟩⟩ := exists_of_realize_sortsApprox hM
    let _ := sortsStructure C
    obtain ⟨hG, hV, hW⟩ :=
      (realize_sortsApprox C n n).1 ((StrongHomClass.realize_sentence e _).2 hM)
    have hw := (realize_dimSentence_natCast C n n).1 hW
    have : Nontrivial V := one_lt_iff_nontrivial.1 (lt_of_lt_of_le (by exact_mod_cast hn) hV)
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    -- choose a basis of `W`, and use the result on `n` forms
    have h₁ : Module.rank K W = n := toENat_eq_natCast.1 hw
    have : Module.Finite K W := rank_lt_aleph0_iff.1 (h₁ ▸ natCast_lt_aleph0)
    let b : W ≃ₗ[K] Fin n → K :=
      (Module.finBasisOfFinrankEq K W (finrank_eq_of_rank_eq h₁)).equivFun
    have hS := (hG.comp_equiv b).separates
    have hG' (d : ℕ) : GenericUpTo C d := by
      have := (GenericUpTo.of_separates hS d).comp_equiv b.symm
      convert! this
      ext v
      simp
    exact (model_iff_of_equiv e _).1 ((sum_model_sortsTheory_iff C).2
      ⟨isGenericMap_iff.2 ⟨hS.infinite, hG'⟩, hw⟩)
  refine ⟨{sortsApprox K 1 n n}, Set.finite_singleton _, fun ψ => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    refine Theory.models_sentence_iff.2 fun M => ?_
  · have : M ⊨ ({sortsApprox K 1 n n} : (sortsLang K 1).Theory) :=
      Theory.model_singleton_iff.2 ((key M).2 M.is_model)
    exact h.realize_sentence M
  · have : M ⊨ sortsTheory K 1 n := (key M).1 (Theory.model_singleton_iff.1 M.is_model)
    exact h.realize_sentence M

/-- For one form in two variables there are finite structures in which any finite part of the axioms
is true. -/
theorem exists_finite_realize_sortsApprox (d : ℕ) :
    ∃ (M : Type) (_ : (sortsLang K 1).Structure M), Finite M ∧ Nonempty M ∧
      (∀ i ≤ d, M ⊨ sortsApprox K 1 (1 : ℕ) i) ∧ ¬ M ⊨ sortsTheory K 1 (1 : ℕ) := by
  obtain ⟨V, _, _, F, _, _, hd, hF⟩ :=
    exists_finite_mixedForms (K := K) (n := 1) (m := 0) (.inr ⟨rfl, rfl⟩) d
  obtain ⟨C, hC⟩ := exists_componentForms_eq F.toForms
  have hS : (componentForms C).Separates := by
    rw [hC]
    intro a ha
    simpa using hF a 0 (.inl ha)
  let _ := sortsStructure C
  refine ⟨V ⊕ (Fin 1 → K), _, inferInstance, ⟨.inl 0⟩, fun i hi => (realize_sortsApprox C _ i).2
    ⟨.of_separates hS i, (Nat.cast_le.2 hi).trans hd,
      (realize_dimSentence_natCast C 1 i).2 (by simp)⟩, fun hM => ?_⟩
  exact not_finite_iff_infinite.2 ((sum_model_sortsTheory_iff C).1 hM).1.infinite inferInstance

/-- **Theorem 7.1 of the paper.** Let `K` be a finite field, let `r ≥ 1` and `1 ≤ w ≤ ∞`, and let
`T` be the theory of all generic alternating maps `C : V^(r+1) → W` for which `W` has dimension `w`,
in the language with two sorts.

1. `T` is finitely axiomatizable if and only if `r = 1` (that is, there are two variables) and
   `2 ≤ w < ∞`.
2. `T` is pseudofinite if and only if `r = 1` and `w = 1`. -/
theorem main_limits (K : Type) [Field K] [Finite K] {r : ℕ} (hr : 1 ≤ r) {w : ℕ∞} (hw : 1 ≤ w) :
    (IsFinitelyAxiomatizable (sortsTheory K r w) ↔ r = 1 ∧ 2 ≤ w ∧ w < ⊤) ∧
      (IsPseudofiniteTheory (sortsTheory K r w) ↔ r = 1 ∧ w = 1) := by
  induction w with
  | top =>
    exact ⟨iff_of_false not_isFinitelyAxiomatizable_sortsTheory_top fun h => lt_irrefl _ h.2.2,
      iff_of_false (not_isPseudofiniteTheory_sortsTheory (.inl ⟨hr, le_top⟩))
        fun h => ENat.top_ne_one h.2⟩
  | coe n =>
    rw [Nat.one_le_cast] at hw
    rw [Nat.ofNat_le_cast, Nat.cast_eq_one, and_iff_left (ENat.natCast_lt_top n)]
    refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · by_contra hne
      by_cases hr' : 2 ≤ r
      · exact not_isFinitelyAxiomatizable_sortsTheory_natCast hr' hw h
      · obtain rfl : r = 1 := by omega
        obtain rfl : n = 1 := by omega
        refine not_isFinitelyAxiomatizable (φ := sortsApprox K 1 (1 : ℕ))
          (fun M _ _ => model_sortsTheory_of_forall) (fun d => ?_) h
        obtain ⟨M, _, -, h₂, h₃, h₄⟩ := exists_finite_realize_sortsApprox (K := K) d
        exact ⟨M, _, h₂, h₃, h₄⟩
    · rintro ⟨rfl, h⟩
      exact isFinitelyAxiomatizable_sortsTheory h
    · by_contra hne
      refine not_isPseudofiniteTheory_sortsTheory ?_ h
      rw [Nat.ofNat_le_cast, Nat.one_le_cast]
      omega
    · rintro ⟨rfl, rfl⟩
      refine isPseudofiniteTheory (φ := sortsApprox K 1 (1 : ℕ))
        (fun M _ _ => model_sortsTheory_of_forall) fun d => ?_
      obtain ⟨M, _, h₁, h₂, h₃, -⟩ := exists_finite_realize_sortsApprox (K := K) d
      exact ⟨M, _, h₁, h₂, h₃⟩

end Theory

end P0128
