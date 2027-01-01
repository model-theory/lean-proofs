module

public import Formalized.Common.ACFStable
public import Formalized.Common.Forking
public import Formalized.Common.Indiscernible
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Formalized.Common.StronglyMinimalForking

/-!
# Algebraically closed fields: definable sets in one variable and the generic type

Let `K` be an algebraically closed field.

* `FirstOrder.Field.finite_or_finite_compl_of_definable₁`: every definable subset of `K` is finite
  or has a finite complement. In other words, `K` is strongly minimal.
* `FirstOrder.Field.sameTypeOver_of_notMem_acl`: two elements that are not algebraic over the set
  `A` have the same type over `A`.
* `FirstOrder.Field.not_typeForks_of_notMem_acl`: if `t` is not algebraic over `B`, then the type of
  `t` over `B` does not fork over any set.

The other statements are about families of elements of `K` that are algebraically independent over
the integers. Such families exist only if `K` has characteristic zero.

* `FirstOrder.Field.sameType_of_algebraicIndependent`: two such families with the same index set
  satisfy the same first-order formulas.
* `FirstOrder.Field.isIndiscernibleSeq_of_algebraicIndependent`,
  `FirstOrder.Field.not_typeForks_of_algebraicIndependent`: a sequence of algebraically independent
  elements is a Morley sequence over the empty set.
* `FirstOrder.Field.exists_algebraicIndependent_seq`: if `K` is uncountable, then every
  transcendental element is the first member of such a sequence.

All this is classical, see D. Marker, *Model theory: an introduction*, Section 3.2. The proofs use
that the type of a tuple is given by the polynomial equations that it satisfies
(`FirstOrder.Field.realize_iff_of_forall_aeval_eq_zero_iff`). For the first statement we consider
infinitely many solutions `xₙ` of a formula `φ(x; b)` and infinitely many elements `yₙ` that are no
solutions. In an ultrapower of `K` the two sequences give two elements that satisfy the same
polynomial equations over `b`, because a polynomial in one variable with infinitely many zeros is
zero. This is a contradiction.
-/

@[expose] public section

universe u v

open Cardinal Filter FirstOrder.Language FirstOrder.Ring

namespace FirstOrder.Field

/-! ### Definable sets in one variable -/

section StronglyMinimal

/-- Let `x₀, x₁, …` be different elements of a field. A polynomial `P(x, y)` vanishes at almost all
points `(xₙ, b)`, with respect to an ultrafilter that contains no finite set, if and only if
`P(x, b)` is the zero polynomial. -/
theorem eventually_aeval_eq_zero_iff {K β : Type*} [Field K] {x : ℕ → K}
    (hx : Function.Injective x) (b : β → K) (P : MvPolynomial (Fin 1 ⊕ β) ℤ) :
    (∀ᶠ n in hyperfilter ℕ, MvPolynomial.aeval (Sum.elim (fun _ => x n) b) P = 0) ↔
      MvPolynomial.aeval (Sum.elim (fun _ => Polynomial.X) fun i => Polynomial.C (b i)) P = 0 := by
  have h (n : ℕ) : MvPolynomial.aeval (Sum.elim (fun _ => x n) b) P = Polynomial.eval (x n)
      (MvPolynomial.aeval (Sum.elim (fun _ => Polynomial.X) fun i => Polynomial.C (b i)) P) := by
    refine Eq.trans ?_ (aeval_ringHom_comp (Polynomial.evalRingHom (x n)) _ P)
    congr 2
    ext (s | s) <;> simp
  simp only [h]
  refine ⟨fun h => Polynomial.eq_zero_of_infinite_isRoot _ ?_, fun h => by simp [h]⟩
  have hinf : {n | Polynomial.eval (x n) (MvPolynomial.aeval (Sum.elim (fun _ => Polynomial.X)
      fun i => Polynomial.C (b i)) P) = 0}.Infinite := fun hfin => hfin.notMem_hyperfilter h
  refine (hinf.image hx.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hn

variable {K : Type u} [Field K] [CompatibleRing K] [IsAlgClosed K]

/-- In an algebraically closed field, a formula `φ(x; b)` in one variable has only finitely many
solutions, or all but finitely many elements are solutions. -/
theorem finite_or_finite_not_realize {β : Type*} (φ : Language.ring.Formula (Fin 1 ⊕ β))
    (b : β → K) :
    {x : K | φ.Realize (Sum.elim (fun _ => x) b)}.Finite ∨
      {x : K | ¬ φ.Realize (Sum.elim (fun _ => x) b)}.Finite := by
  by_contra! h
  let x := h.1.natEmbedding
  let y := h.2.natEmbedding
  have key := eventually_realize_iff_of_forall_aeval_eq_zero_iff (U := hyperfilter ℕ)
    (V := hyperfilter ℕ) (a := fun n => Sum.elim (fun _ => (x n : K)) b)
    (b := fun n => Sum.elim (fun _ => (y n : K)) b) (fun P =>
      (eventually_aeval_eq_zero_iff (Subtype.val_injective.comp x.injective) b P).trans
        (eventually_aeval_eq_zero_iff (Subtype.val_injective.comp y.injective) b P).symm) φ
  obtain ⟨n, hn⟩ := (key.1 (Eventually.of_forall fun n => (x n).2)).exists
  exact (y n).2 hn

/-- **An algebraically closed field is strongly minimal**: every definable set of elements is finite
or has a finite complement. -/
theorem finite_or_finite_compl_of_definable₁ {D : Set K}
    (hD : (Set.univ : Set K).Definable₁ Language.ring D) : D.Finite ∨ Dᶜ.Finite := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  have h : D = {x : K | (φ.relabel Sum.swap).Realize (Sum.elim (fun _ => x) (↑))} := by
    refine Set.ext fun x => (Set.ext_iff.1 hφ fun _ => x).trans ?_
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_swap]
  rw [h]
  exact finite_or_finite_not_realize _ _

/-- In every model of the theory of algebraically closed fields of characteristic `p`, a definable
set of elements is finite or has a finite complement. -/
theorem finite_or_finite_compl_of_model_ACF (p : ℕ) (N : Type u) [Language.ring.Structure N]
    [Nonempty N] [N ⊨ Theory.ACF p] (D : Set N)
    (hD : (Set.univ : Set N).Definable₁ Language.ring D) : D.Finite ∨ Dᶜ.Finite := by
  let _ := fieldOfModelACF p N
  have := modelField_of_modelACF p N
  let _ := compatibleRingOfModelField N
  have := isAlgClosed_of_model_ACF p N
  exact finite_or_finite_compl_of_definable₁ hD

end StronglyMinimal

/-! ### The generic type -/

section Generic

variable {K : Type u} [Field K]

/-- Let `t` be transcendental over `R`. A polynomial `P(x, y)` with integral coefficients vanishes
at `(t, b)`, where `b` is a tuple from `R`, if and only if `P(x, b)` is the zero polynomial. -/
theorem aeval_eq_zero_iff_of_transcendental {R β : Type*} [CommRing R] [Algebra R K] {t : K}
    (ht : Transcendental R t) (b : β → R) (P : MvPolynomial (Fin 1 ⊕ β) ℤ) :
    MvPolynomial.aeval (Sum.elim (fun _ => t) fun i => algebraMap R K (b i)) P = 0 ↔
      MvPolynomial.aeval (Sum.elim (fun _ => Polynomial.X) fun i => Polynomial.C (b i)) P = 0 := by
  have h : MvPolynomial.aeval (Sum.elim (fun _ => t) fun i => algebraMap R K (b i)) P =
      Polynomial.aeval t (MvPolynomial.aeval
        (Sum.elim (fun _ : Fin 1 => Polynomial.X) fun i => Polynomial.C (b i)) P) := by
    refine Eq.trans ?_ (aeval_ringHom_comp
      ((Polynomial.aeval t : Polynomial R →ₐ[R] K) : Polynomial R →+* K) _ P)
    congr 2
    ext (s | s) <;> simp
  rw [h]
  exact ⟨transcendental_iff.1 ht _, fun h => by rw [h, map_zero]⟩

variable [CompatibleRing K] {A : Set K} {t t' : K}

/-- An element outside the model-theoretic algebraic closure of `A` is transcendental over the ring
of the elements of this closure. -/
theorem transcendental_of_notMem_acl (ht : t ∉ Language.ring.acl K A) :
    Transcendental (aclSubring A) t := fun ⟨_, hp, h⟩ =>
  ht (mem_acl_of_aeval_eq_zero (fun r => r.2)
    ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 hp) h)

variable [IsAlgClosed K]

/-- **The generic type.** In an algebraically closed field, any two elements outside the
model-theoretic algebraic closure of a set `A` have the same type over `A`. -/
theorem sameTypeOver_of_notMem_acl (ht : t ∉ Language.ring.acl K A)
    (ht' : t' ∉ Language.ring.acl K A) :
    Language.ring.SameTypeOver A (fun _ : Fin 1 => t) fun _ => t' := by
  let b (a : A) : aclSubring A := ⟨a, (Language.ring.acl K).le_closure A a.2⟩
  exact realize_iff_of_forall_aeval_eq_zero_iff fun P =>
    (aeval_eq_zero_iff_of_transcendental (transcendental_of_notMem_acl ht) b P).trans
      (aeval_eq_zero_iff_of_transcendental (transcendental_of_notMem_acl ht') b P).symm

/-- In an algebraically closed field, let `t` be an element outside the model-theoretic algebraic
closure of the set `B`. Then the type of `t` over `B` does not fork over any set. -/
theorem not_typeForks_of_notMem_acl {B : Set K} (ht : t ∉ Language.ring.acl K B) (C : Set K) :
    ¬ Language.ring.TypeForks (fun _ : Fin 1 => t) B C :=
  Language.not_typeForks_of_notMem_acl (T := Theory.ACF (ringChar K))
    (finite_or_finite_compl_of_model_ACF _) ht C

end Generic

/-! ### Sequences of algebraically independent elements -/

section Sequences

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- The transcendence bases of an uncountable algebraically closed field are infinite. -/
theorem infinite_of_isTranscendenceBasis (hK : ℵ₀ < #K) {s : Set K}
    (hs : IsTranscendenceBasis ℤ ((↑) : s → K)) : Infinite s := by
  have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs mk_int.le hK
  exact infinite_iff.2 (lift_injective h ▸ hK.le)

/-- An uncountable algebraically closed field of characteristic zero contains a transcendental
element. -/
theorem exists_transcendental [CharZero K] (hK : ℵ₀ < #K) : ∃ t : K, Transcendental ℤ t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ K
  have := infinite_of_isTranscendenceBasis hK hs
  exact ⟨_, hs.1.transcendental (Classical.arbitrary s)⟩

/-- In an uncountable algebraically closed field of characteristic zero, every transcendental
element is the first member of an infinite sequence of algebraically independent elements. -/
theorem exists_algebraicIndependent_seq [CharZero K] (hK : ℵ₀ < #K) {t : K}
    (ht : Transcendental ℤ t) : ∃ c : ℕ → K, c 0 = t ∧ AlgebraicIndependent ℤ c := by
  classical
  have ht' : AlgebraicIndepOn ℤ id ({t} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set K))).2 ht
  obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset ht'
  have := infinite_of_isTranscendenceBasis hK hs
  let t' : s := ⟨t, hts rfl⟩
  let f : ℕ ↪ s := Infinite.natEmbedding s
  refine ⟨fun n => Equiv.swap (f 0) t' (f n), ?_, ?_⟩
  · simp [t']
  · exact hs.1.comp (fun n => Equiv.swap (f 0) t' (f n))
      ((_root_.Equiv.injective _).comp f.injective)

variable [CompatibleRing K]

/-- Let `a` and `b` be two families of elements of an algebraically closed field with the same index
set. If each of them is algebraically independent, then they satisfy the same first-order
formulas. -/
theorem sameType_of_algebraicIndependent {γ : Type*} {a b : γ → K} (ha : AlgebraicIndependent ℤ a)
    (hb : AlgebraicIndependent ℤ b) : Language.ring.SameType a b :=
  realize_iff_of_forall_aeval_eq_zero_iff fun _ =>
    (map_eq_zero_iff _ ha).trans (map_eq_zero_iff _ hb).symm

variable {c : ℕ → K}

/-- A sequence of algebraically independent elements of an algebraically closed field is
indiscernible over the empty set. -/
theorem isIndiscernibleSeq_of_algebraicIndependent (hc : AlgebraicIndependent ℤ c) :
    Language.ring.IsIndiscernibleSeq (∅ : Set K) fun i (_ : Fin 1) => c i :=
  have h {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
      AlgebraicIndependent ℤ fun x : Fin n × Fin 1 => c (f x.1) :=
    hc.comp (fun x : Fin n × Fin 1 => f x.1)
      (hf.injective.comp fun _ _ hxy => Prod.ext hxy (Subsingleton.elim _ _))
  isIndiscernibleSeq_empty_iff.2 fun _ _ _ hf hf' => sameType_of_algebraicIndependent (h hf) (h hf')

/-- Let `c₀, c₁, …` be algebraically independent elements of an algebraically closed field. Then the
type of `cᵢ` over the earlier elements does not fork over the empty set. -/
theorem not_typeForks_of_algebraicIndependent (hc : AlgebraicIndependent ℤ c) (i : ℕ) :
    ¬ Language.ring.TypeForks (fun _ : Fin 1 => c i)
      (∅ ∪ {x | ∃ j < i, ∃ _ : Fin 1, x = c j}) (∅ : Set K) :=
  (isIndiscernibleSeq_of_algebraicIndependent hc).not_typeForks (T := Theory.ACF (ringChar K))
    (finite_or_finite_compl_of_model_ACF _) hc.injective i

end Sequences

end FirstOrder.Field
