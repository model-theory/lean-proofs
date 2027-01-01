module

public import Formalized.P0095.DefTools
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# P0095: minimal fields of positive characteristic

F. O. Wagner proved that infinite minimal fields of positive characteristic are algebraically closed
(*Minimal fields*, J. Symb. Log. 65 (2000), 1833–1835). This file follows Wagner's proof, as T.
Gogacz and K. Krupiński outline it (*On regular groups and fields*, J. Symb. Log. 79 (2014),
826–844). Let `K` be a minimal field of characteristic `p > 0`.

1. Every element of `K` is an `n`-th power, for all `n > 0`, and has the form `x ^ p - x`
   (`P0095.exists_pow_eq`, `P0095.exists_pow_sub_eq`).
2. Hence `K` contains all finite fields of characteristic `p`, and so an algebraic closure `k` of
   the field with `p` elements (`P0095.nonempty_galoisField_hom`,
   `P0095.nonempty_algebraicClosure_hom`).
3. The field `k` is an elementary substructure of `K` (`P0095.exists_elementaryEmbedding`).
4. Therefore `K` is algebraically closed (`P0095.isAlgClosed_of_isMinimal_of_charP`).

In step 1, every element is written as a quotient or a difference of two values of the map, which is
possible because all but finitely many elements are values.

In step 2, the finite fields are embedded into `K` by induction. Let `q` be a prime divisor of `n`.
To get the field with `p ^ n` elements, we adjoin a root in `K` of a polynomial `X ^ q - e` or
`X ^ p - X - e` to the field with `p ^ (n / q * (q - 1))` elements. Over this field, such a
polynomial is irreducible if it has no root.

In step 3, some power of the Frobenius map fixes the parameters from `k` that occur in a given
formula. If an element outside of `k` satisfies the formula, then so do its images under the powers
of this map, and these images are distinct. So the formula defines an infinite set. This set is
cofinite, and hence it contains an element of `k`.

The paper *Minimal fields are algebraically closed* uses steps 1 and 2 only, and only for fields in
which all elements are algebraic over the prime field. Its proof of step 1 uses that an infinite
definable subgroup of a minimal group is the whole group, and its proof of step 2 uses
Artin–Schreier theory and Kummer theory. The paper treats all other minimal fields of positive
characteristic together with those of characteristic zero, by means of the cutting theorem.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter Polynomial

universe u

namespace P0095

/-! ### Equations that have solutions in every minimal field -/

section Equations

variable {K : Type u} [Field K] [CompatibleRing K]

/-- Every element of a minimal field is an `n`-th power. -/
theorem exists_pow_eq (h : Language.ring.IsMinimal K) {n : ℕ} (hn : 0 < n) (e : K) :
    ∃ x, x ^ n = e := by
  have := h.infinite
  rcases eq_or_ne e 0 with rfl | he
  · exact ⟨0, zero_pow hn.ne'⟩
  have h₁ := eventually_exists_eval_eq h (X ^ n) (by rwa [natDegree_X_pow])
  simp only [eval_pow, eval_X] at h₁
  -- For all but finitely many `y`, both `y` and `e * y` are `n`-th powers.
  have h₂ := (mul_right_injective₀ he).tendsto_cofinite.eventually h₁
  obtain ⟨y, ⟨⟨x, hx⟩, ⟨z, hz⟩⟩, hy⟩ := ((h₁.and h₂).and (eventually_cofinite_ne 0)).exists
  exact ⟨z / x, by rw [div_pow, hx, hz, mul_div_cancel_right₀ _ hy]⟩

/-- Every element of a minimal field of characteristic `p` has the form `x ^ p - x`. -/
theorem exists_pow_sub_eq (h : Language.ring.IsMinimal K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : K) : ∃ x, x ^ p - x = e := by
  have := h.infinite
  have hp : p.Prime := Fact.out
  have h₁ := eventually_exists_eval_eq h (X ^ p - X)
    (by rw [natDegree_X_pow_sub_X hp.one_lt]; exact hp.pos)
  simp only [eval_sub, eval_pow, eval_X] at h₁
  -- For all but finitely many `y`, both `y` and `e + y` have this form.
  have h₂ := (add_right_injective e).tendsto_cofinite.eventually h₁
  obtain ⟨y, ⟨x, hx⟩, ⟨z, hz⟩⟩ := (h₁.and h₂).exists
  exact ⟨z - x, by rw [sub_pow_char]; linear_combination hz - hx⟩

end Equations

/-! ### Finite subfields -/

section FiniteSubfields

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Let `q` be a prime number, and let `E` be the field with `p ^ m` elements, where `m` is a
positive multiple of `q - 1`. If `E` is contained in `K`, then some irreducible polynomial of degree
`q` over `E` has a root in `K`. For `q ≠ p`, the condition on `m` implies that `E` contains a root
of unity of order `q`. -/
theorem exists_irreducible_eval₂_eq_zero (hpow : ∀ q : ℕ, q.Prime → ∀ e : K, ∃ x, x ^ q = e)
    (has : ∀ e : K, ∃ x, x ^ p - x = e) {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hqm : q - 1 ∣ m)
    (j : GaloisField p m →+* K) :
    ∃ g : (GaloisField p m)[X], Irreducible g ∧ g.natDegree = q ∧ ∃ z : K, g.eval₂ j z = 0 := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne q p with rfl | hqp
  · -- The map `w ↦ w ^ q - w` on `E` is not injective, and so it is not surjective.
    obtain ⟨e, he⟩ : ∃ e : GaloisField q m, ∀ w, w ^ q - w ≠ e := by
      by_contra! hc
      have hinj : Function.Injective fun w : GaloisField q m => w ^ q - w :=
        Finite.injective_iff_surjective.2 hc
      exact zero_ne_one (hinj (by simp [hp.ne_zero]))
    obtain ⟨z, hz⟩ := has (j e)
    refine ⟨X ^ q - X - C e, TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C q he, ?_, z, ?_⟩
    · rw [natDegree_sub_C, natDegree_X_pow_sub_X hq.one_lt]
    · simp [hz]
  · have hdvd : q ∣ Nat.card (GaloisField p m)ˣ := by
      rw [Nat.card_units, GaloisField.card p m hm]
      obtain ⟨r, rfl⟩ := hqm
      have hco : p.Coprime q := (Nat.coprime_primes hp hq).2 (Ne.symm hqp)
      have h₁ := (Nat.ModEq.pow_totient hco).pow r
      rw [Nat.totient_prime hq, one_pow, ← pow_mul] at h₁
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h₁.symm
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' q hdvd
    -- The map `w ↦ w ^ q` on `E` is not injective, and so it is not surjective.
    obtain ⟨e, he⟩ : ∃ e : GaloisField p m, ∀ w, w ^ q ≠ e := by
      by_contra! hc
      have hinj : Function.Injective fun w : GaloisField p m => w ^ q :=
        Finite.injective_iff_surjective.2 hc
      have h₁ : (ζ : GaloisField p m) = 1 := hinj (by
        simp only [one_pow]
        rw [← Units.val_pow_eq_pow_val, ← hζ, pow_orderOf_eq_one, Units.val_one])
      rw [Units.val_eq_one.1 h₁, orderOf_one] at hζ
      exact hq.one_lt.ne hζ
    obtain ⟨z, hz⟩ := hpow q hq (j e)
    exact ⟨X ^ q - C e, irreducible_X_pow_sub_C_of_prime hq he, natDegree_X_pow_sub_C _, z,
      by simp [hz]⟩

/-- Let `K` be a field of characteristic `p`. If the equations `x ^ q = e`, for all prime numbers
`q`, and `x ^ p - x = e` have solutions in `K` for all `e`, then `K` contains all finite fields of
characteristic `p`. -/
theorem nonempty_galoisField_hom (hpow : ∀ q : ℕ, q.Prime → ∀ e : K, ∃ x, x ^ q = e)
    (has : ∀ e : K, ∃ x, x ^ p - x = e) (n : ℕ) (hn : 0 < n) :
    Nonempty (GaloisField p n →+* K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain rfl | hn1 : n = 1 ∨ 1 < n := by omega
  · exact ⟨(ZMod.castHom (dvd_refl p) K).comp (GaloisField.equivZmodP p : _ →+* ZMod p)⟩
  -- Let `n = q * r`, where `q` is a prime number. The field with `p ^ (r * (q - 1))` elements is
  -- contained in `K`, and we adjoin a root of an irreducible polynomial `g` of degree `q` to it.
  have hq : n.minFac.Prime := Nat.minFac_prime hn1.ne'
  obtain ⟨r, hr⟩ : n.minFac ∣ n := n.minFac_dvd
  generalize n.minFac = q at hq hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm0 : 0 < r * (q - 1) := Nat.mul_pos hr0 (Nat.sub_pos_of_lt hq.one_lt)
  obtain ⟨j⟩ := ih (r * (q - 1)) (by
    rw [hr, mul_comm q r]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq.pos one_pos) hr0) hm0
  obtain ⟨g, hg, hgq, z, hz⟩ :=
    exists_irreducible_eval₂_eq_zero hpow has hm0.ne' hq (dvd_mul_left _ _) j
  have : Fact (Irreducible g) := ⟨hg⟩
  have hfin : Module.finrank (ZMod p) (AdjoinRoot g) = r * (q - 1) * q := by
    rw [← Module.finrank_mul_finrank (ZMod p) (GaloisField p (r * (q - 1))) (AdjoinRoot g),
      GaloisField.finrank p hm0.ne', (AdjoinRoot.powerBasis hg.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, hgq]
  have : Module.Finite (ZMod p) (AdjoinRoot g) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.mul_pos hm0 hq.pos)
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod p)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := GaloisField p n)
    (L := AdjoinRoot g) (by
      rw [GaloisField.finrank p hn.ne', hfin, hr]
      exact ⟨q - 1, by ring⟩)
  exact ⟨(AdjoinRoot.lift j z hz).comp (f : GaloisField p n →+* AdjoinRoot g)⟩

/-- A field that contains all finite fields of characteristic `p` contains an algebraic closure of
the field with `p` elements. -/
theorem nonempty_algebraicClosure_hom
    (H : ∀ n : ℕ, 0 < n → Nonempty (GaloisField p n →+* K)) :
    Nonempty (AlgebraicClosure (ZMod p) →+* K) := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  suffices hs : ∀ s : AlgebraicClosure (ZMod p), IsIntegral (ZMod p) s ∧
      ((minpoly (ZMod p) s).map (algebraMap (ZMod p) K)).Splits by
    obtain ⟨f⟩ := IntermediateField.nonempty_algHom_of_splits hs
    exact ⟨f⟩
  intro s
  have hs : IsIntegral (ZMod p) s := Algebra.IsIntegral.isIntegral s
  refine ⟨hs, ?_⟩
  -- An irreducible polynomial of degree `n` over the field with `p` elements divides
  -- `X ^ p ^ n - X`, and this polynomial splits in the field with `p ^ n` elements.
  have hf : Irreducible (minpoly (ZMod p) s) := minpoly.irreducible hs
  generalize minpoly (ZMod p) s = f at hf
  obtain ⟨j⟩ := H f.natDegree hf.natDegree_pos
  have hdvd : f ∣ X ^ p ^ f.natDegree - X := by
    simpa using hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 (dvd_refl _)
  have hsplit : ((X ^ p ^ f.natDegree - X : (ZMod p)[X]).map
      (algebraMap (ZMod p) (GaloisField p f.natDegree))).Splits :=
    (FiniteField.isSplittingField_of_nat_card_eq p _
      (GaloisField.card p _ hf.natDegree_pos.ne')).splits
  have hmap : algebraMap (ZMod p) K = j.comp (algebraMap (ZMod p) (GaloisField p f.natDegree)) :=
    Subsingleton.elim _ _
  rw [hmap, ← Polynomial.map_map]
  refine (hsplit.of_dvd (map_ne_zero (X_pow_sub_X_ne_zero ?_)) (map_dvd _ hdvd)).map j
  exact Nat.one_lt_pow hf.natDegree_pos.ne' (Fact.out : p.Prime).one_lt

end FiniteSubfields

/-! ### An elementary substructure -/

section Elementary

/-- A homomorphism of fields is an embedding of structures in the language of rings. -/
def embeddingOfRingHom {k K : Type*} [Field k] [Field K] [CompatibleRing k] [CompatibleRing K]
    (i : k →+* K) : k ↪[Language.ring] K where
  toFun := i
  inj' := i.injective
  map_fun' {n} f x := by cases f <;> simp
  map_rel' r := by cases r

theorem pow_pow_mul_eq_self {R : Type*} [Monoid R] {a : R} {p m : ℕ} (ha : a ^ p ^ m = a) (N : ℕ) :
    a ^ p ^ (m * N) = a := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, ha]

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]

/-- An element of `K` that is fixed by a power of the Frobenius map lies in every algebraically
closed subfield. -/
theorem mem_range_of_pow_eq_self {k : Type*} [Field k] [IsAlgClosed k] (i : k →+* K) {a : K} {m : ℕ}
    (hm : m ≠ 0) (ha : a ^ p ^ m = a) : a ∈ i.range := by
  refine (IsAlgClosed.splits (X ^ p ^ m - X : k[X])).mem_range_of_isRoot (X_pow_sub_X_ne_zero
    (Nat.one_lt_pow hm (Fact.out : p.Prime).one_lt)) ?_
  simp [ha]

variable [CompatibleRing K]

/-- The set of all `y` that satisfy a given formula together with a given tuple is definable. -/
theorem def_realize_snoc {n : ℕ} (φ : Language.ring.BoundedFormula Empty (n + 1)) (x : Fin n → K) :
    Def {v : Unit → K | φ.Realize default (Fin.snoc x (v ()) : Fin (n + 1) → K)} := by
  have hS : Def {w : Empty ⊕ Fin (n + 1) → K | φ.toFormula.Realize w} :=
    (Set.empty_definable_iff.2 ⟨φ.toFormula, rfl⟩).mono (Set.empty_subset _)
  have h := def_subst hS (F := fun j (v : Unit → K) =>
    Sum.elim default (Fin.snoc x (v ()) : Fin (n + 1) → K) j) fun j => ?_
  · simpa [Function.comp_def] using h
  · rcases j with j | j
    · exact j.elim
    · induction j using Fin.lastCases with
      | last => simpa using defFun_var ()
      | cast j => simpa using defFun_const (x j)

variable [CharP K p]

/-- Let `K` be a minimal field of characteristic `p`. If `K` contains an algebraic closure `k` of
the field with `p` elements, then `k` is an elementary substructure of `K`: the embedding of `k`
into `K` is elementary. -/
theorem exists_elementaryEmbedding (h : Language.ring.IsMinimal K) {k : Type*} [Field k]
    [CompatibleRing k] [IsAlgClosed k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (i : k →+* K) : ∃ f : k ↪ₑ[Language.ring] K, ⇑f = i := by
  classical
  have : PerfectRing K p := PerfectRing.ofSurjective K p fun e =>
    exists_pow_eq h (Fact.out : p.Prime).pos e
  -- By the Tarski–Vaught test, it suffices to show the following. If `a` satisfies the formula `φ`
  -- together with a tuple `x` from `k`, then so does some element of `k`.
  refine ⟨(embeddingOfRingHom i).toElementaryEmbedding fun n φ x a ha => ?_, rfl⟩
  change φ.Realize default (Fin.snoc (i ∘ x) a : Fin (n + 1) → K) at ha
  change ∃ b : k, φ.Realize default (Fin.snoc (i ∘ x) (i b) : Fin (n + 1) → K)
  by_contra! hc
  have hai : a ∉ i.range := by
    rintro ⟨b, rfl⟩
    exact hc b ha
  -- Some power of the Frobenius map fixes the tuple `x`. Its powers map `a` to elements that
  -- satisfy `φ` as well.
  obtain ⟨m, hm, hx⟩ := TauCeti.FiniteField.exists_ne_zero_forall_pow_natCard_pow_eq_self
    (K := ZMod p) (s := Finset.univ.image x) fun a _ => Algebra.IsAlgebraic.isAlgebraic a
  have hX (N : ℕ) : φ.Realize default (Fin.snoc (i ∘ x) (a ^ p ^ (m * N)) : Fin (n + 1) → K) := by
    let σ : K ≃[Language.ring] K :=
      languageEquivEquivRingEquiv.symm (iterateFrobeniusEquiv K p (m * N))
    have hσ := (StrongHomClass.realize_boundedFormula σ φ).2 ha
    have hfix : σ ∘ i ∘ x = i ∘ x := by
      ext l
      have hl := hx (x l) (by simp)
      rw [Nat.card_zmod] at hl
      change i (x l) ^ p ^ (m * N) = i (x l)
      rw [← map_pow, pow_pow_mul_eq_self hl]
    rw [Fin.comp_snoc, hfix, Subsingleton.elim (σ ∘ default) default] at hσ
    exact hσ
  -- These elements are distinct, because `a` does not lie in `k`.
  have hinf : {y | φ.Realize default (Fin.snoc (i ∘ x) y : Fin (n + 1) → K)}.Infinite := by
    intro hfin
    obtain ⟨N₁, N₂, hlt, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hX
    refine hai (mem_range_of_pow_eq_self (p := p) (m := m * (N₂ - N₁)) i
      (Nat.mul_ne_zero hm (Nat.sub_ne_zero_of_lt hlt)) (iterateFrobenius_inj K p (m * N₁) ?_))
    simp only [iterateFrobenius_def]
    rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hlt.le, heq]
  -- So all but finitely many elements of `K` satisfy `φ`, and `k` is infinite.
  have hev := (eventually_iff_infinite h (def_realize_snoc φ (i ∘ x))).2 hinf
  obtain ⟨b, hb⟩ := (i.injective.tendsto_cofinite.eventually hev).exists
  exact hc b hb

end Elementary

/-- **Wagner's theorem**: every infinite minimal field of positive characteristic is algebraically
closed. -/
theorem isAlgClosed_of_isMinimal_of_charP (K : Type u) [Field K] [CompatibleRing K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (h : Language.ring.IsMinimal K) : IsAlgClosed K := by
  obtain ⟨i⟩ : Nonempty (AlgebraicClosure (ZMod p) →+* K) := nonempty_algebraicClosure_hom
    (nonempty_galoisField_hom (fun q hq => exists_pow_eq h hq.pos) (exists_pow_sub_eq h p))
  let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
  obtain ⟨f, -⟩ := exists_elementaryEmbedding h i
  have : (Theory.ACF p).Model K := f.elementarilyEquivalent.theory_model
  exact FirstOrder.Field.isAlgClosed_of_model_ACF p K

end P0095
