module

public import Formalized.P0095.Orders
public import Formalized.P0095.LocallyFiniteCut
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# P0095: minimal fields that are locally finite

A field is *locally finite* if each of its finite subsets generates a finite subfield
(`P0095.IsLocallyFinite`). The results of `Formalized.P0095.Arithmetic` and
`Formalized.P0095.Orders` are proved there for fields that are not locally finite. This file
treats the infinite locally finite fields, and so it removes this hypothesis from three of the
results. Let `K` be an infinite field with additional structure (`P0095.DefinesRing`).

1. If some uniformly definable family of finite subsets of `K` is cofinal
   (`P0095.HasCofinalFamily`), then the family of all finite subsets of `K` is uniformly definable
   (`P0095.isUniformlyDefinable_finite_of_infinite`).
2. If `K` is minimal, then no uniformly definable family of finite subsets of `K` is cofinal
   (`P0095.not_hasCofinalFamily_of_isMinimal`).
3. If `K` is minimal, then the quantifier "for all but finitely many" commutes with itself
   (`P0095.eventually_comm_of_isMinimal`), and every strict partial order on `K` that is definable
   with parameters is definable with parameters from equality alone
   (`P0095.definable_empty_of_isStrictOrder_of_isMinimal`). So there are no ordered minimal fields.

## The proof

* **Finite sets.** Let `K` be locally finite, and let `A` be a finite subset of `K`. It is contained
  in a member `T` of the given family. By `Formalized.P0095.LocallyFiniteCut`, there are another
  member `S` of the family, a fractional linear transformation `g` without pole in `T` and an
  element `c` such that `A` is the set of all `x` in `T` with `g x ∈ S`, or the set of all `x` in
  `T` such that `g x = y ^ 2 + c * y` for some `y` in `S`. One formula describes all sets of these
  two kinds, and they are finite.
* **No cofinal family.** Let `K` be minimal and locally finite. Then `K` is algebraically closed
  (`P0095.isAlgClosed_of_isMinimal_of_definesRing`). If there is a cofinal family, then formulas may
  contain quantifiers over finite subsets of `K`. Let `l` and `l'` be two different prime numbers
  that are not the characteristic. The following set is definable: the set of all `x` for which some
  finite set that contains `x` and is closed under the multiplication contains no `y` with
  `y ^ l = x`. It contains every root of unity whose order is a power of `l`, except for `1`, and no
  root of unity whose order is a power of `l'`. So this set and its complement are infinite
  (`P0095.exists_definableMap_infinite_of_isAlgClosed`), which is impossible in a minimal field.
* **Orders.** The proofs in `Formalized.P0095.Orders` use only that there is no cofinal family.

The proof is the one of the paper. In the second step, the paper speaks of finite subgroups of the
multiplicative group and uses that `K` contains elements of every order that is prime to the
characteristic. Here only the roots of unity of the orders `l ^ k` and `l' ^ k` are used.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w

namespace P0095

/-! ### All finite sets are uniformly definable -/

section Finite

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- **All finite sets are uniformly definable**, in locally finite fields. Let `K` be an infinite
locally finite field with additional structure. If some uniformly definable family of finite subsets
of `K` is cofinal, then the family of all finite subsets of `K` is uniformly definable. -/
theorem isUniformlyDefinable_finite_of_isLocallyFinite [Infinite K] (hK : IsLocallyFinite K)
    (h : HasCofinalFamily L K) : IsUniformlyDefinable L {S : Set K | S.Finite} := by
  classical
  obtain ⟨𝓕, h𝓕, hfin, hcof⟩ := h
  obtain ⟨n, Y, Φ, hY, hΦ, h𝓕⟩ := h𝓕.exists_definableMap
  -- We consider the sets of all `x` in a member of the family that a fractional linear
  -- transformation `g` maps into another member `S`, or into the set of all `y ^ 2 + c * y` with
  -- `y` in `S`. The parameters are the two members, the coefficients of `g`, the element `c`, and
  -- an element that is zero in the first case and not zero in the second case.
  let Y' (w : (Fin n ⊕ Fin n) ⊕ Fin 6 → K) : Prop :=
    Y (fun i => w (.inl (.inl i))) ∧ Y fun i => w (.inl (.inr i))
  let Φ' (w : (Fin n ⊕ Fin n) ⊕ Fin 6 → K) : Set K :=
    {x | x ∈ Φ (fun i => w (.inl (.inl i))) ∧ w (.inr 2) * x + w (.inr 3) ≠ 0 ∧
      ∃ z, z * (w (.inr 2) * x + w (.inr 3)) = w (.inr 0) * x + w (.inr 1) ∧
        ((w (.inr 5) = 0 ∧ z ∈ Φ fun i => w (.inl (.inr i))) ∨
          (w (.inr 5) ≠ 0 ∧
            ∃ y, y ∈ Φ (fun i => w (.inl (.inr i))) ∧ y ^ 2 + w (.inr 4) * y = z))}
  have hY' : L.DefinableMap K Y' := by fun_prop
  have hΦ' : L.DefinableMap K Φ' := by fun_prop
  convert isUniformlyDefinable_of_definableMap hY' hΦ' using 1
  ext A
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hA
    obtain ⟨T, hT, hAT⟩ := hcof A hA
    obtain ⟨y, hy, rfl⟩ := (h𝓕 T).1 hT
    obtain ⟨Ω, hΩ⟩ := exists_finset_forall_cutsOut_or hK (hfin _ hT).toFinset
    obtain ⟨S, hS, hΩS⟩ := hcof Ω Ω.finite_toSet
    obtain ⟨y', hy', rfl⟩ := (h𝓕 S).1 hS
    have hSf := hfin _ hS
    rcases hΩ hSf.toFinset (fun x hx => hSf.mem_toFinset.2 (hΩS hx)) hA.toFinset
      (by simpa using hAT) with ⟨a, b, c₀, d, -, hpole, hiff⟩ | ⟨c, a, b, c₀, d, -, hpole, hiff⟩
    · simp only [Set.Finite.mem_toFinset] at hpole hiff
      refine ⟨Sum.elim (Sum.elim y y') ![a, b, c₀, d, 0, 0], ⟨hy, hy'⟩, ?_⟩
      ext x
      simp only [Φ', Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      constructor
      · intro hx
        exact ⟨hAT hx, hpole x (hAT hx), _, div_mul_cancel₀ _ (hpole x (hAT hx)),
          Or.inl ⟨by simp, (hiff x (hAT hx)).1 hx⟩⟩
      · rintro ⟨hx, hx', z, hz, ⟨-, hz'⟩ | ⟨h0, -⟩⟩
        · rwa [hiff x hx, ← (eq_div_iff hx').2 hz]
        · simp at h0
    · simp only [Set.Finite.mem_toFinset, Finset.mem_image] at hpole hiff
      refine ⟨Sum.elim (Sum.elim y y') ![a, b, c₀, d, c, 1], ⟨hy, hy'⟩, ?_⟩
      ext x
      simp only [Φ', Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      constructor
      · intro hx
        obtain ⟨y₁, hy₁, hy₁'⟩ := (hiff x (hAT hx)).1 hx
        exact ⟨hAT hx, hpole x (hAT hx), _, div_mul_cancel₀ _ (hpole x (hAT hx)),
          Or.inr ⟨by simp, y₁, hy₁, hy₁'⟩⟩
      · rintro ⟨hx, hx', z, hz, ⟨h0, -⟩ | ⟨-, y₁, hy₁, hz'⟩⟩
        · simp at h0
        · rw [hiff x hx, ← (eq_div_iff hx').2 hz]
          exact ⟨y₁, hy₁, hz'⟩
  · rintro ⟨w, ⟨hw, -⟩, rfl⟩
    exact (hfin _ ((h𝓕 _).2 ⟨_, hw, rfl⟩)).subset fun x hx => hx.1

/-- **All finite sets are uniformly definable.** Let `K` be an infinite field with additional
structure. If some uniformly definable family of finite subsets of `K` is cofinal, then the family
of all finite subsets of `K` is uniformly definable. -/
theorem isUniformlyDefinable_finite_of_infinite [Infinite K] (h : HasCofinalFamily L K) :
    IsUniformlyDefinable L {S : Set K | S.Finite} := by
  by_cases hK : IsLocallyFinite K
  · exact isUniformlyDefinable_finite_of_isLocallyFinite hK h
  · exact isUniformlyDefinable_finite hK h

end Finite

/-! ### Roots of unity -/

section Roots

/-- In every field there are two different prime numbers that are not zero in the field. -/
theorem exists_two_primes (K : Type w) [Field K] :
    ∃ l l' : ℕ, l.Prime ∧ l'.Prime ∧ l ≠ l' ∧ (l : K) ≠ 0 ∧ (l' : K) ≠ 0 := by
  by_cases h2 : (2 : K) = 0
  · refine ⟨3, 5, Nat.prime_three, Nat.prime_five, by norm_num, fun h => ?_, fun h => ?_⟩
    · exact one_ne_zero (α := K) (by push_cast at h; linear_combination h - h2)
    · exact one_ne_zero (α := K) (by push_cast at h; linear_combination h - 2 * h2)
  · by_cases h3 : (3 : K) = 0
    · refine ⟨2, 5, Nat.prime_two, Nat.prime_five, by norm_num, by simpa using h2, fun h => ?_⟩
      exact h2 (by push_cast at h; linear_combination h - h3)
    · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by norm_num, by simpa using h2,
        by simpa using h3⟩

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- Let `K` be an algebraically closed field with additional structure in which the family of all
finite subsets of `K` is uniformly definable. Then some definable subset of `K` is infinite and has
an infinite complement. -/
theorem exists_definableMap_infinite_of_isAlgClosed [IsAlgClosed K]
    (h : IsUniformlyDefinable L {S : Set K | S.Finite}) :
    ∃ Q : K → Prop, L.DefinableMap K Q ∧ {x | Q x}.Infinite ∧ {x | ¬Q x}.Infinite := by
  obtain ⟨l, l', hl, hl', hne, h0, h0'⟩ := exists_two_primes K
  have : NeZero (l : K) := ⟨h0⟩
  have : NeZero (l' : K) := ⟨h0'⟩
  -- `Q x` holds if some finite set that contains `x` and is closed under the multiplication
  -- contains no `y` with `y ^ l = x`
  let Q : K → Prop := fun x => ∃ E : Set K, E.Finite ∧ x ∈ E ∧
    (∀ a, a ∈ E → ∀ b, b ∈ E → a * b ∈ E) ∧ ∀ y, y ∈ E → y ^ l ≠ x
  refine ⟨Q, definableMap_exists_finite h (by fun_prop), ?_, ?_⟩
  · -- it holds for the roots of unity whose order is a power of `l`, except for `1`
    have hex : ∀ k : ℕ, ∃ ζ : K, IsPrimitiveRoot ζ (l ^ (k + 1)) := fun k =>
      HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (l ^ (k + 1))
    choose ζ hζ using hex
    refine Set.infinite_of_injective_forall_mem (f := ζ) (fun i j hij => ?_) fun k => ?_
    · exact Nat.succ_injective (Nat.pow_right_injective hl.two_le ((hζ i).unique (hij ▸ hζ j)))
    · refine ⟨{y | y ^ l ^ (k + 1) = 1}, ?_, (hζ k).pow_eq_one, fun a ha b hb => ?_,
        fun y hy hyx => ?_⟩
      · refine (Polynomial.nthRootsFinset (l ^ (k + 1)) (1 : K)).finite_toSet.subset fun y hy => ?_
        exact Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset (pow_pos hl.pos _) _).2 hy)
      · change (a * b) ^ l ^ (k + 1) = 1
        rw [mul_pow, show a ^ l ^ (k + 1) = 1 from ha, show b ^ l ^ (k + 1) = 1 from hb, one_mul]
      · have h₁ : ζ k ^ l ^ k = 1 := by
          rw [← hyx, ← pow_mul, ← pow_succ']
          exact hy
        exact (hζ k).pow_ne_one_of_pos_of_lt (pow_pos hl.pos k).ne'
          (Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self k)) h₁
  · -- it does not hold for the roots of unity whose order is a power of `l'`
    have hex : ∀ k : ℕ, ∃ ζ : K, IsPrimitiveRoot ζ (l' ^ (k + 1)) := fun k =>
      HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (l' ^ (k + 1))
    choose ζ hζ using hex
    refine Set.infinite_of_injective_forall_mem (f := ζ) (fun i j hij => ?_) fun k => ?_
    · exact Nat.succ_injective (Nat.pow_right_injective hl'.two_le ((hζ i).unique (hij ▸ hζ j)))
    · rintro ⟨E, -, hxE, hmul, hno⟩
      have hcop : Nat.Coprime l (l' ^ (k + 1)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes hl hl').2 hne)
      obtain ⟨i, -, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
        (Nat.one_lt_pow (Nat.succ_ne_zero k) hl'.one_lt)
      have hpow : ∀ j : ℕ, ζ k ^ (j + 1) ∈ E := fun j => by
        induction j with
        | zero => simpa using hxE
        | succ j ih =>
          rw [pow_succ]
          exact hmul _ ih _ hxE
      have hi0 : i ≠ 0 := by
        rintro rfl
        simp at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      refine hno _ (hpow j) ?_
      rw [← pow_mul, mul_comm, ← Nat.div_add_mod (l * (j + 1)) (l' ^ (k + 1)), hi, pow_succ,
        pow_mul, (hζ k).pow_eq_one, one_pow, one_mul]

end Roots

/-! ### Minimal fields -/

section Main

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- **No cofinal families in minimal fields.** Let `K` be a minimal field with additional
structure. Then no uniformly definable family of finite subsets of `K` is cofinal: for every such
family there is a finite subset of `K` that is not contained in any member of the family. -/
theorem not_hasCofinalFamily_of_isMinimal (h : L.IsMinimal K) : ¬HasCofinalFamily L K := by
  intro hfam
  by_cases hK : IsLocallyFinite K
  · have := h.infinite
    have := isAlgClosed_of_isMinimal_of_definesRing K L h
    obtain ⟨Q, hQ, h₁, h₂⟩ := exists_definableMap_infinite_of_isAlgClosed
      (isUniformlyDefinable_finite_of_isLocallyFinite hK hfam)
    rcases h.finite_or_finite hQ with h' | h'
    exacts [h₁ h', h₂ h']
  · exact not_hasCofinalFamily hK h hfam

/-- **The quantifier "for all but finitely many" commutes with itself.** Let `K` be a minimal field
with additional structure, and let `r` be a binary relation on `K` that is definable with
parameters. Then the following two statements are equivalent: for all but finitely many `x`, the
relation `r x y` holds for all but finitely many `y`; and for all but finitely many `y`, the
relation `r x y` holds for all but finitely many `x`. -/
theorem eventually_comm_of_isMinimal (h : L.IsMinimal K) {r : K → K → Prop}
    (hr : (univ : Set K).Definable L {v : Fin 2 → K | r (v 0) (v 1)}) :
    (∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) ↔ ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y := by
  have hr' := definableMap_of_definable₂ hr
  exact ⟨eventually_comm_of_not_hasCofinalFamily h (not_hasCofinalFamily_of_isMinimal h) hr',
    eventually_comm_of_not_hasCofinalFamily h (not_hasCofinalFamily_of_isMinimal h)
      (r := fun x y => r y x) (by fun_prop)⟩

/-- **Definable partial orders on minimal fields.** Let `K` be a field with additional structure,
that is, `K` is a structure for a language `L` in which the field operations are definable with
parameters. Suppose that `K` is minimal: `K` is infinite, and every subset of `K` that is definable
with parameters is finite or cofinite. Then every strict partial order `r` on `K` that is definable
with parameters is definable with parameters from equality alone. This means that it is definable in
the language without symbols. On every set there is exactly one structure for this language. -/
theorem definable_empty_of_isStrictOrder_of_isMinimal [Language.empty.Structure K]
    (h : L.IsMinimal K) (r : K → K → Prop) [IsStrictOrder K r]
    (hr : (univ : Set K).Definable L {v : Fin 2 → K | r (v 0) (v 1)}) :
    (univ : Set K).Definable Language.empty {v : Fin 2 → K | r (v 0) (v 1)} :=
  definable_empty_of_isStrictOrder_of_not_hasCofinalFamily h (not_hasCofinalFamily_of_isMinimal h) r
    (definableMap_of_definable₂ hr)

end Main

end P0095
