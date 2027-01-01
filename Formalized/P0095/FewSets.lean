module

public import Formalized.P0095.AlmostEqual
public import Formalized.P0095.LocallyFinite
import Formalized.P0095.PosChar
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# P0095: fields with few definable sets

Two sets are *almost equal* if their symmetric difference is finite (`P0095.AlmostEqual`). An
infinite structure is minimal if and only if each of its definable subsets is almost equal to the
empty set or to the whole structure. For infinite fields, weaker conditions are enough. This file
proves the proposition of the paper *Minimal fields are algebraically closed* on fields with few
definable sets, and the statements that the paper derives from its proof. Let `K` be an infinite
field with additional structure (`P0095.DefinesRing`). Its characteristic is arbitrary, and
definable means definable with parameters.

* `P0095.isMinimal_of_finite_classes` and `P0095.isAlgClosed_of_finite_classes`: suppose that the
  definable subsets of `K` fall into only finitely many classes with respect to almost equality
  (`P0095.almostEqualClasses`). Then `K` is minimal, and so it is algebraically closed.
* `P0095.isMinimal_of_forall_finite_classes` and `P0095.isAlgClosed_of_forall_finite_classes`: the
  same is true if, for every formula `φ(x, y)`, where `y` is a tuple of variables, the sets
  `φ(K, c)` fall into only finitely many classes when `c` ranges over all tuples of elements of `K`.
  The number of classes may depend on `φ`.
* `P0095.isMinimal_iff_almostEqual_add_one`: `K` is minimal if and only if `X + 1` is almost equal
  to `X` for every definable subset `X` of `K`. Instead of `X + 1` one may take all translates
  `X + a` (`P0095.isMinimal_iff_almostEqual_add`).
* `P0095.isMinimal_of_isDMinimal` and `P0095.isAlgClosed_of_isDMinimal`: if `K` cannot be divided
  into more than `d` infinite definable sets, for some `d` (`P0095.IsDMinimal`), then `K` is minimal
  and algebraically closed. By `P0095.finite_classes_iff_exists_isDMinimal`, this is another form of
  the first statement.

The condition on single formulas and the condition with `d` are due to B. Poizat, *Quelques
tentatives de définir une notion générale de groupes et de corps de dimension un et de déterminer
leurs propriétés algébriques*, Confluentes Math. 1 (2009), 111–122, Sections 3 and 5. Poizat showed
that a field with one of these properties is algebraically closed if its characteristic is positive.
The first two steps of the following proof are essentially Poizat's.

## The proof

1. **Translations.** Suppose that there are only finitely many classes. Every element `a` of `K`
   induces a map from the finite set of the classes to itself, because the translation `x ↦ x + a`
   preserves definability and almost equality. Since `K` is infinite, two different elements induce
   the same map. So there is `d ≠ 0` such that every definable set is almost equal to its translate
   by `d`. If `a ≠ 0`, then we apply this to the set `(d / a) * X` and see that `X` is almost equal
   to `X + a`. So every definable subset of `K` is almost equal to all its translates
   (`P0095.IsTranslationInvariant`). The other steps use only this property. The argument works for
   every family of sets that is closed under translations and under multiplication by nonzero
   elements (`P0095.eventually_add_mem_iff_of_finite_classes`). If the hypothesis is about single
   formulas, then we take, for every formula `φ(x, y)`, the family of all sets that are defined by
   `φ(b * x + a, c)` with `b ≠ 0`.
2. **Subgroups.** Every infinite definable subgroup `G` of the additive or of the multiplicative
   group of `K` is equal to the whole group (`P0095.IsTranslationInvariant.addSubgroup_eq_top`,
   `P0095.IsTranslationInvariant.subgroup_eq_top`). In the first case, let `a` be in `K`. By the
   first step there is `x` in `G` such that `x + a` lies in `G`, and so `a` lies in `G`. In the
   second case, let `c ≠ 0`. The sets `c * G` and `c⁻¹ * G` are almost equal to their translates by
   `1`. So there is `u` in `G` such that `c * u + 1` lies in `c * G` and `c⁻¹ * u⁻¹ + 1` lies in
   `c⁻¹ * G`. This means that `v = u + c⁻¹` and `w = u⁻¹ + c` lie in `G`. Since `c * v = u * w`, the
   element `c` lies in `G`.
3. **A cofinal family.** Suppose that a definable subset `X` of `K` is infinite and has an infinite
   complement. For `a` in `K`, let `D a` be the set of all `x` such that exactly one of the elements
   `x` and `x + a` lies in `X`. It is finite by the first step. The uniformly definable family of
   the sets `D a ∪ D a'` is cofinal (`P0095.IsTranslationInvariant.hasCofinalFamily`). Indeed, let
   `A` be a finite subset of `K`. By the first step, the following holds for all but finitely many
   `a`: for every `x` in `A`, the element `x + a` lies in `X` if and only if `a` lies in `X`. So we
   can choose `a` outside of `X` such that no `x + a` with `x` in `A` lies in `X`, and `a'` in `X`
   such that all `x + a'` lie in `X`. Then `D a` contains the elements of `A` that lie in `X`, and
   `D a'` contains the others.
4. **The contradiction.** By `P0095.isUniformlyDefinable_finite_of_infinite`, all finite subsets of
   `K` are uniformly definable, and so formulas may contain quantifiers over finite subsets of `K`.
   If `K` has characteristic zero, then the set of natural numbers is definable. But it does not
   meet its translate by `1 / 2`, which contradicts the first step. Let `K` have characteristic
   `p > 0`. By the second step, every element of `K` has the form `x ^ q`, for every prime number
   `q`, and the form `x ^ p - x`. It follows as in `Formalized.P0095.PosChar` that `K` contains an
   algebraic closure of the field with `p` elements. Let `l ≠ p` be a prime number. The elements of
   the multiplicative group whose order is a power of `l` form an infinite subgroup, and it is not
   the whole group. It is definable: an element `x` belongs to it if and only if `x` lies in a
   finite set that is closed under the map `y ↦ y ^ l`, and every such set contains `1`
   (`P0095.definableMap_exists_pow_pow_eq_one`). This contradicts the second step.

The first three steps are those of the paper. In the fourth step, the paper distinguishes whether
the field is locally finite. If it is not and if the characteristic is `p > 0`, then the paper
considers the set of the powers of an element that is transcendental over the prime field. This set
does not meet its translate by `1`. If the field is locally finite, then the paper considers the
subgroup of all elements whose order is not divisible by `l`. Here the subgroup of all elements
whose order is a power of `l` is used for all fields of characteristic `p`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w

namespace P0095

/-! ### Translates -/

section Translates

variable {K : Type w} [Field K]

/-- A set is almost equal to its translate by `a` if and only if, for all but finitely many `x`, the
elements `x` and `x + a` both lie in the set or both lie outside of it. -/
theorem almostEqual_image_add_iff {X : Set K} {a : K} :
    AlmostEqual ((· + a) '' X) X ↔ ∀ᶠ x in cofinite, (x + a ∈ X ↔ x ∈ X) := by
  have key (x : K) : x + a ∈ (· + a) '' X ↔ x ∈ X := (add_left_injective a).mem_set_image
  rw [almostEqual_iff]
  constructor <;> intro h
  · refine ((add_left_injective a).tendsto_cofinite.eventually h).mono fun x hx => ?_
    exact ((key x).symm.trans hx).symm
  · refine ((sub_left_injective (b := a)).tendsto_cofinite.eventually h).mono fun x hx => ?_
    rw [← key (x - a), sub_add_cancel] at hx
    exact hx.symm

variable {𝓕 : Set (Set K)} (hmul : ∀ X ∈ 𝓕, ∀ b : K, b ≠ 0 → {x | b * x ∈ X} ∈ 𝓕)

include hmul

/-- Let `𝓕` be a family of subsets of `K` that is closed under multiplication by nonzero elements.
If every member of `𝓕` is almost equal to its translate by a fixed element `d ≠ 0`, then every
member is almost equal to all its translates. -/
theorem eventually_add_mem_iff {d : K} (hd : d ≠ 0)
    (h : ∀ X ∈ 𝓕, ∀ᶠ x in cofinite, (x + d ∈ X ↔ x ∈ X)) {X : Set K} (hX : X ∈ 𝓕) (a : K) :
    ∀ᶠ x in cofinite, (x + a ∈ X ↔ x ∈ X) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h₁ := (mul_right_injective₀ (div_ne_zero hd ha)).tendsto_cofinite.eventually
      (h _ (hmul X hX (a / d) (div_ne_zero ha hd)))
    refine h₁.mono fun x hx => ?_
    have e₁ : a / d * (d / a * x + d) = x + a := by field_simp
    have e₂ : a / d * (d / a * x) = x := by field_simp
    simpa only [Set.mem_ofPred_eq, e₁, e₂] using hx

/-- **Translations.** Let `𝓕` be a family of subsets of an infinite field `K` that is closed under
translations and under multiplication by nonzero elements. If its members fall into only finitely
many classes with respect to almost equality, then every member is almost equal to all its
translates. -/
theorem eventually_add_mem_iff_of_finite_classes [Infinite K]
    (hadd : ∀ X ∈ 𝓕, ∀ a : K, {x | x + a ∈ X} ∈ 𝓕) (hfin : (almostEqualClasses 𝓕).Finite)
    {X : Set K} (hX : X ∈ 𝓕) (a : K) : ∀ᶠ x in cofinite, (x + a ∈ X ↔ x ∈ X) := by
  -- Every element of `K` induces a map from the set of classes to itself. Two different elements
  -- `a₁` and `a₂` induce the same map, and so the translation by `a₁ - a₂` fixes all classes.
  have := hfin.to_subtype
  choose r hr hr' using fun q : almostEqualClasses 𝓕 => q.2
  let f (a : K) (q : almostEqualClasses 𝓕) : almostEqualClasses 𝓕 :=
    ⟨_, mem_image_of_mem _ (hadd _ (hr q) a)⟩
  obtain ⟨a₁, a₂, hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine eventually_add_mem_iff hmul (sub_ne_zero.2 hne) (fun X hX => ?_) hX a
  let q : almostEqualClasses 𝓕 := ⟨_, mem_image_of_mem _ hX⟩
  have h₁ : AlmostEqual {x | x + a₁ ∈ r q} {x | x + a₂ ∈ r q} :=
    Quotient.exact (congrArg Subtype.val (congrFun hf q))
  have h₂ : AlmostEqual (r q) X := Quotient.exact (hr' q)
  rw [almostEqual_iff] at h₁ h₂
  have h₃ (a : K) := (add_left_injective a).tendsto_cofinite.eventually h₂
  have h₄ := (h₁.and (h₃ a₁)).and (h₃ a₂)
  refine ((sub_left_injective (b := a₂)).tendsto_cofinite.eventually h₄).mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq, sub_add_cancel] at hx
  rw [show x + (a₁ - a₂) = x - a₂ + a₁ by ring, ← hx.1.2, ← hx.2, hx.1.1]

end Translates

/-! ### Fields in which definable sets are almost equal to their translates -/

section Invariant

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K]

/-- Every definable subset of `K` is almost equal to all its translates. This is the result of the
first step of the proof, and the other steps use only this property. For infinite fields it is
equivalent to minimality (`P0095.isMinimal_iff_almostEqual_add`). -/
def IsTranslationInvariant (L : Language.{u, v}) (K : Type w) [Field K] [L.Structure K] : Prop :=
  ∀ X : Set K, (univ : Set K).Definable₁ L X → ∀ a : K, AlmostEqual ((· + a) '' X) X

/-- The same property for definable conditions: for all but finitely many `x`, a definable condition
holds for `x + a` if and only if it holds for `x`. -/
theorem IsTranslationInvariant.eventually (h : IsTranslationInvariant L K) {p : K → Prop}
    (hp : L.DefinableMap K p) (a : K) : ∀ᶠ x in cofinite, (p (x + a) ↔ p x) :=
  almostEqual_image_add_iff.1 (h _ (definableMap_iff_definable₁.1 hp) a)

/-- **Subgroups of the additive group.** Every infinite definable subgroup of `(K, +)` is equal
to `K`. -/
theorem IsTranslationInvariant.addSubgroup_eq_top (h : IsTranslationInvariant L K)
    {G : AddSubgroup K} (hG : (univ : Set K).Definable₁ L (G : Set K))
    (hinf : (G : Set K).Infinite) : G = ⊤ := by
  refine (AddSubgroup.eq_top_iff' G).2 fun a => ?_
  obtain ⟨x, hx, hxa⟩ := ((frequently_cofinite_iff_infinite.2 hinf).and_eventually
    (h.eventually (definableMap_iff_definable₁.2 hG) a)).exists
  exact (G.add_mem_cancel_left hx).1 (hxa.2 hx)

variable [DefinesRing L K]

/-- **Subgroups of the multiplicative group.** Every infinite definable subgroup of the
multiplicative group of `K` is equal to the whole group. -/
theorem IsTranslationInvariant.subgroup_eq_top (h : IsTranslationInvariant L K) {G : Subgroup Kˣ}
    (hG : (univ : Set K).Definable₁ L ((↑) '' (G : Set Kˣ))) (hinf : (G : Set Kˣ).Infinite) :
    G = ⊤ := by
  have hG' : L.DefinableMap K (· ∈ ((↑) '' (G : Set Kˣ) : Set K)) :=
    definableMap_iff_definable₁.2 hG
  refine (Subgroup.eq_top_iff' G).2 fun c => ?_
  -- The sets `c * G` and `c⁻¹ * G` are almost equal to their translates by `1`.
  have h₁ := h.eventually (p := fun x => (↑c⁻¹ : K) * x ∈ ((↑) '' (G : Set Kˣ) : Set K))
    (hG'.comp (by fun_prop)) 1
  have h₂ := h.eventually (p := fun x => (c : K) * x ∈ ((↑) '' (G : Set Kˣ) : Set K))
    (hG'.comp (by fun_prop)) 1
  have hinj₁ : Function.Injective fun u : Kˣ => (↑(c * u) : K) :=
    Units.val_injective.comp (mul_right_injective c)
  have hinj₂ : Function.Injective fun u : Kˣ => (↑(c⁻¹ * u⁻¹) : K) :=
    Units.val_injective.comp ((mul_right_injective c⁻¹).comp inv_injective)
  -- So `u + c⁻¹` and `u⁻¹ + c` lie in `G` for some element `u` of `G`.
  obtain ⟨u, hu, hu₁, hu₂⟩ := ((frequently_cofinite_iff_infinite.2 hinf).and_eventually
    ((hinj₁.tendsto_cofinite.eventually h₁).and (hinj₂.tendsto_cofinite.eventually h₂))).exists
  obtain ⟨v, hv, hv'⟩ := hu₁.2 ⟨u, hu, by simp⟩
  obtain ⟨w, hw, hw'⟩ := hu₂.2 ⟨u⁻¹, G.inv_mem hu, by simp⟩
  have key : c = u * w * v⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext
    push_cast at hv' hw' ⊢
    rw [hv', hw']
    field_simp
    ring
  rw [key]
  exact G.mul_mem (G.mul_mem hu hw) (G.inv_mem hv)

/-- **A cofinal family.** If some definable condition holds for infinitely many elements of `K` and
fails for infinitely many elements of `K`, then some uniformly definable family of finite subsets of
`K` is cofinal. -/
theorem IsTranslationInvariant.hasCofinalFamily (h : IsTranslationInvariant L K) {p : K → Prop}
    (hp : L.DefinableMap K p) (hinf : {x | p x}.Infinite) (hinf' : {x | ¬p x}.Infinite) :
    HasCofinalFamily L K := by
  -- For two parameters `a` and `a'`, we take the set of all `x` such that the condition holds for
  -- exactly one of `x` and `x + a`, or for exactly one of `x` and `x + a'`.
  let Φ (c : Fin 2 → K) : Set K := {x | ¬(p (x + c 0) ↔ p x) ∨ ¬(p (x + c 1) ↔ p x)}
  have hΦ : L.DefinableMap K Φ := by fun_prop
  refine ⟨_, isUniformlyDefinable_of_definableMap (.const_prop True) hΦ, ?_, fun A hA => ?_⟩
  · rintro _ ⟨c, -, rfl⟩
    exact (eventually_cofinite.1 (h.eventually hp (c 0))).union
      (eventually_cofinite.1 (h.eventually hp (c 1)))
  · -- The condition fails for all `x + a` with `x` in `A`, and it holds for all `x + a'`.
    have key : ∀ᶠ a in cofinite, ∀ x ∈ A, (p (x + a) ↔ p a) :=
      (eventually_all_finite hA).2 fun x _ => by simpa only [add_comm x] using h.eventually hp x
    obtain ⟨a, ha, haA⟩ :=
      ((frequently_cofinite_iff_infinite.2 hinf').and_eventually key).exists
    obtain ⟨a', ha', haA'⟩ :=
      ((frequently_cofinite_iff_infinite.2 hinf).and_eventually key).exists
    refine ⟨_, ⟨![a, a'], trivial, rfl⟩, fun x hx => ?_⟩
    by_cases hpx : p x
    · exact Or.inl fun hiff => ha ((haA x hx).1 (hiff.2 hpx))
    · exact Or.inr fun hiff => hpx (hiff.1 ((haA' x hx).2 ha'))

/-- **The contradiction in characteristic zero.** If all finite subsets of `K` were uniformly
definable, then the set of natural numbers would be definable. But it does not meet its translate by
`1 / 2`. -/
theorem IsTranslationInvariant.not_isUniformlyDefinable_of_charZero [CharZero K]
    (h : IsTranslationInvariant L K) : ¬IsUniformlyDefinable L {S : Set K | S.Finite} := by
  intro hfin
  have hN : L.DefinableMap K (· ∈ range (Nat.cast : ℕ → K)) :=
    definableMap_iff_definable₁.2 (definable_range_natCast hfin)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ((frequently_cofinite_iff_infinite.2
    (infinite_range_of_injective (Nat.cast_injective (R := K)))).and_eventually
      (h.eventually hN (1 / 2))).exists
  obtain ⟨m, hm⟩ := hn.2 ⟨n, rfl⟩
  have h2 : ((2 * m : ℕ) : K) = ((2 * n + 1 : ℕ) : K) := by
    push_cast
    rw [hm]
    ring
  have := Nat.cast_injective h2
  omega

section Surjective

variable [Infinite K]

/-- Every element of `K` is a `q`-th power, for all `q > 0`. -/
theorem IsTranslationInvariant.exists_pow_eq (h : IsTranslationInvariant L K) {q : ℕ} (hq : 0 < q)
    (e : K) : ∃ x, x ^ q = e := by
  rcases eq_or_ne e 0 with rfl | he
  · exact ⟨0, zero_pow hq.ne'⟩
  -- We apply the result on subgroups to the group of all `q`-th powers.
  have hrange : ((↑) '' ((powMonoidHom q : Kˣ →* Kˣ).range : Set Kˣ) : Set K) =
      {x | x ≠ 0 ∧ ∃ y, y ^ q = x} := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨Units.ne_zero _, u, by simp⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨_, ⟨Units.mk0 y (ne_zero_pow hq.ne' hx), rfl⟩, by simp⟩
  have htop := h.subgroup_eq_top (G := (powMonoidHom q : Kˣ →* Kˣ).range) ?_ ?_
  · obtain ⟨u, hu⟩ := htop ▸ Subgroup.mem_top (Units.mk0 e he)
    exact ⟨u, by simpa using congrArg Units.val hu⟩
  · rw [hrange]
    exact definableMap_iff_definable₁.1 (by fun_prop)
  · refine Set.Infinite.of_image Units.val ?_
    rw [hrange]
    have hinf := infinite_range_eval (K := K) (Polynomial.X ^ q)
      (by rwa [Polynomial.natDegree_X_pow])
    refine (hinf.sdiff (finite_singleton 0)).mono ?_
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    exact ⟨hy, y, by simp⟩

/-- If `K` has characteristic `p`, then every element of `K` has the form `x ^ p - x`. -/
theorem IsTranslationInvariant.exists_pow_sub_eq (h : IsTranslationInvariant L K) (p : ℕ)
    [Fact p.Prime] [CharP K p] (e : K) : ∃ x, x ^ p - x = e := by
  have hp : p.Prime := Fact.out
  let f : K →+ K := (frobenius K p : K →+ K) - AddMonoidHom.id K
  have hrange : (f.range : Set K) = {x | ∃ y, y ^ p - y = x} := rfl
  have htop := h.addSubgroup_eq_top (G := f.range) ?_ ?_
  · have he : e ∈ f.range := htop ▸ AddSubgroup.mem_top e
    exact he
  · rw [hrange]
    exact definableMap_iff_definable₁.1 (by fun_prop)
  · refine (infinite_range_eval (K := K) (Polynomial.X ^ p - Polynomial.X)
      (by rw [Polynomial.natDegree_X_pow_sub_X hp.one_lt]; exact hp.pos)).mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y, by simp [f, frobenius_def]⟩

end Surjective

/-- Suppose that all finite subsets of `K` are uniformly definable. Then the set of all elements of
the multiplicative group whose order is a power of `l` is definable. An element `x` belongs to it if
and only if `x` lies in a finite set that is closed under the map `y ↦ y ^ l`, and every such set
contains `1`. -/
theorem definableMap_exists_pow_pow_eq_one (h : IsUniformlyDefinable L {S : Set K | S.Finite})
    (l : ℕ) : L.DefinableMap K fun x : K => ∃ k : ℕ, x ^ l ^ k = 1 := by
  have key (x : K) : (∃ k : ℕ, x ^ l ^ k = 1) ↔
      (∃ E : Set K, E.Finite ∧ x ∈ E ∧ ∀ y, y ∈ E → y ^ l ∈ E) ∧
        ¬∃ E : Set K, E.Finite ∧ (x ∈ E ∧ ∀ y, y ∈ E → y ^ l ∈ E) ∧ (1 : K) ∉ E := by
    have hmem (E : Set K) (hx : x ∈ E) (hE : ∀ y, y ∈ E → y ^ l ∈ E) (k : ℕ) : x ^ l ^ k ∈ E := by
      induction k with
      | zero => simpa using hx
      | succ k ih => simpa only [pow_succ, pow_mul] using hE _ ih
    let O : Set K := range fun k : ℕ => x ^ l ^ k
    have hO : x ∈ O ∧ ∀ y, y ∈ O → y ^ l ∈ O := by
      refine ⟨⟨0, by simp⟩, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, by simp only [pow_succ, pow_mul]⟩
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨O, ?_, hO⟩, fun ⟨E, _, ⟨hx, hE⟩, h1⟩ => h1 (hk ▸ hmem E hx hE k)⟩
      -- the powers `x ^ l ^ j` with `j ≥ k` are equal to `1`
      refine ((finite_Iic k).image fun j => x ^ l ^ j).subset ?_
      rintro _ ⟨j, rfl⟩
      rcases le_total j k with hj | hj
      · exact ⟨j, hj, rfl⟩
      · refine ⟨k, mem_Iic.2 le_rfl, ?_⟩
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
        simp only [pow_add, pow_mul, hk, one_pow]
    · rintro ⟨⟨E, hfin, hx, hE⟩, hno⟩
      by_contra hc
      exact hno ⟨O, hfin.subset (range_subset_iff.2 (hmem E hx hE)), hO, hc⟩
  simp only [key]
  exact (definableMap_exists_finite h (by fun_prop)).and
    (definableMap_exists_finite h (by fun_prop)).not

/-- **The contradiction in positive characteristic.** If all finite subsets of `K` were uniformly
definable, then the elements whose order is a power of a prime number `l` would form a definable
subgroup of the multiplicative group. But this subgroup is infinite, and it is not the whole
group. -/
theorem IsTranslationInvariant.not_isUniformlyDefinable_of_charP [Infinite K]
    (h : IsTranslationInvariant L K) (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬IsUniformlyDefinable L {S : Set K | S.Finite} := by
  intro hfin
  -- `K` contains an algebraic closure of its prime field, and so it contains roots of unity.
  obtain ⟨i⟩ : Nonempty (AlgebraicClosure (ZMod p) →+* K) := nonempty_algebraicClosure_hom
    (nonempty_galoisField_hom (fun q hq => h.exists_pow_eq hq.pos) (h.exists_pow_sub_eq p))
  have hex (n : ℕ) (hn : (n : K) ≠ 0) : ∃ ζ : K, IsPrimitiveRoot ζ n := by
    have : NeZero (n : AlgebraicClosure (ZMod p)) :=
      ⟨fun h' => hn (by simpa using congrArg i h')⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) n
    exact ⟨i ζ, hζ.map_of_injective i.injective⟩
  obtain ⟨l, l', hl, hl', hne, h0, h0'⟩ := exists_two_primes K
  have htop : CommGroup.primaryComponent Kˣ l = ⊤ := h.subgroup_eq_top ?_ ?_
  · -- a root of unity of order `l'` does not belong to the subgroup
    obtain ⟨ζ, hζ⟩ := hex l' h0'
    obtain ⟨u, rfl⟩ := hζ.isUnit hl'.ne_zero
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 (htop ▸ Subgroup.mem_top u)
    have hdvd := hζ.dvd_of_pow_eq_one (l := l ^ k) (by simpa using congrArg Units.val hk)
    exact hne ((Nat.prime_dvd_prime_iff_eq hl' hl).1 (hl'.dvd_of_dvd_pow hdvd)).symm
  · convert definableMap_iff_definable₁.1 (definableMap_exists_pow_pow_eq_one hfin l) using 1
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 hu
      exact ⟨k, by simpa using congrArg Units.val hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨u, rfl⟩ := IsUnit.of_pow_eq_one hk (pow_ne_zero k hl.ne_zero)
      exact ⟨u, CommGroup.mem_primaryComponent.2 ⟨k, Units.ext (by simpa using hk)⟩, rfl⟩
  · -- the roots of unity of the orders `l ^ (k + 1)` belong to the subgroup
    choose ζ hζ using fun k : ℕ => hex (l ^ (k + 1)) (by exact_mod_cast pow_ne_zero _ h0)
    refine Set.Infinite.of_image Units.val (Set.infinite_of_injective_forall_mem (f := ζ)
      (fun j k hjk => ?_) fun k => ?_)
    · exact Nat.succ_injective (Nat.pow_right_injective hl.two_le ((hζ j).unique (hjk ▸ hζ k)))
    · obtain ⟨u, hu⟩ := (hζ k).isUnit (pow_ne_zero _ hl.ne_zero)
      refine ⟨u, CommGroup.mem_primaryComponent.2 ⟨k + 1, Units.ext ?_⟩, hu⟩
      simpa [hu] using (hζ k).pow_eq_one

/-- An infinite field with additional structure is minimal if all its definable subsets are almost
equal to all their translates. -/
theorem IsTranslationInvariant.isMinimal [Infinite K] (h : IsTranslationInvariant L K) :
    L.IsMinimal K := by
  refine ⟨inferInstance, fun X hX => ?_⟩
  by_contra! hc
  have hfin := isUniformlyDefinable_finite_of_infinite
    (h.hasCofinalFamily (definableMap_iff_definable₁.2 hX) hc.1 hc.2)
  obtain ⟨p, _⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact h.not_isUniformlyDefinable_of_charP p hfin
  · have : CharZero K := CharP.charP_to_charZero K
    exact h.not_isUniformlyDefinable_of_charZero hfin

end Invariant

/-! ### The theorems -/

section Main

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- **Minimality and translates.** Let `K` be an infinite field with additional structure. Then `K`
is minimal if and only if every definable subset `X` of `K` is almost equal to all its translates
`X + a`. -/
theorem isMinimal_iff_almostEqual_add [Infinite K] : L.IsMinimal K ↔
    ∀ X : Set K, (univ : Set K).Definable₁ L X → ∀ a : K, AlmostEqual ((· + a) '' X) X := by
  refine ⟨fun h X hX a => almostEqual_image_add_iff.2 ?_, IsTranslationInvariant.isMinimal⟩
  have key {p : K → Prop} (hp : ∀ᶠ x in cofinite, p x) : ∀ᶠ x in cofinite, p (x + a) ∧ p x :=
    ((add_left_injective a).tendsto_cofinite.eventually hp).and hp
  rcases h.2 X hX with hfin | hfin
  · exact (key hfin.eventually_cofinite_notMem).mono fun x hx => iff_of_false hx.1 hx.2
  · exact (key (eventually_cofinite.2 hfin)).mono fun x hx => iff_of_true hx.1 hx.2

/-- **Minimality and the translates by `1`.** Let `K` be an infinite field with additional
structure. Then `K` is minimal if and only if, for every definable subset `X` of `K`, the sets
`X + 1` and `X` are almost equal, that is, they differ by only finitely many elements. -/
theorem isMinimal_iff_almostEqual_add_one [Infinite K] : L.IsMinimal K ↔
    ∀ X : Set K, (univ : Set K).Definable₁ L X → AlmostEqual ((· + 1) '' X) X := by
  refine isMinimal_iff_almostEqual_add.trans ⟨fun h X hX => h X hX 1, fun h X hX a => ?_⟩
  refine almostEqual_image_add_iff.2 (eventually_add_mem_iff
    (𝓕 := {X | (univ : Set K).Definable₁ L X}) (fun X hX b _ => ?_) one_ne_zero
    (fun X hX => almostEqual_image_add_iff.1 (h X hX)) hX a)
  have hX' : L.DefinableMap K (· ∈ X) := definableMap_iff_definable₁.2 hX
  exact definableMap_iff_definable₁.1 (hX'.comp (by fun_prop))

/-- **Fields with few definable sets.** Let `K` be an infinite field with additional structure.
Suppose that the definable subsets of `K` fall into only finitely many classes with respect to
almost equality. Then `K` is minimal. -/
theorem isMinimal_of_finite_classes [Infinite K]
    (h : (almostEqualClasses {X : Set K | (univ : Set K).Definable₁ L X}).Finite) :
    L.IsMinimal K := by
  refine isMinimal_iff_almostEqual_add.2 fun X hX a => almostEqual_image_add_iff.2
    (eventually_add_mem_iff_of_finite_classes (fun X hX b _ => ?_) (fun X hX a => ?_) h hX a)
  all_goals
    have hX' : L.DefinableMap K (· ∈ X) := definableMap_iff_definable₁.2 hX
    exact definableMap_iff_definable₁.1 (hX'.comp (by fun_prop))

/-- An infinite field with additional structure is algebraically closed if its definable subsets
fall into only finitely many classes with respect to almost equality. -/
theorem isAlgClosed_of_finite_classes [Infinite K]
    (h : (almostEqualClasses {X : Set K | (univ : Set K).Definable₁ L X}).Finite) :
    IsAlgClosed K :=
  isAlgClosed_of_isMinimal_of_definesRing K L (isMinimal_of_finite_classes h)

/-- **Finitely many classes for every formula.** Let `K` be an infinite field with additional
structure. Suppose that, for every formula `φ(x, y)` without parameters, where `x` is a single
variable and `y` is a tuple of variables, the sets `φ(K, c)` fall into only finitely many classes
with respect to almost equality when `c` ranges over all tuples of elements of `K`. The number of
classes may depend on `φ`. Then `K` is minimal. -/
theorem isMinimal_of_forall_finite_classes [Infinite K]
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), (almostEqualClasses
      (range fun c : Fin n → K => {x : K | φ.Realize (Sum.elim (fun _ => x) c)})).Finite) :
    L.IsMinimal K := by
  refine isMinimal_iff_almostEqual_add.2 fun X hX a => almostEqual_image_add_iff.2 ?_
  -- a formula without parameters that defines `X` together with a tuple `c₀`
  obtain ⟨n, c₀, φ, hφ⟩ := exists_formula_of_definable (L := L) (J := Unit) fun _ => hX
  let Ψ (c : Fin n → K) : Set K := {x | (φ ()).Realize (Sum.elim c fun _ => x)}
  have hΨ : L.DefinableMap K Ψ := by
    have hφ' : L.DefinableMap K fun v : Fin n ⊕ Fin 1 → K => (φ ()).Realize v :=
      definableMap_iff_definable.2 ((empty_definable_iff.2 ⟨φ (), rfl⟩).mono (empty_subset _))
    exact .ofPred (hφ'.comp (.pi (Sum.rec (fun i => (DefinableMap.apply i).comp .fst)
      fun _ => .snd)))
  -- the family of all sets that are defined by `φ(b * x + a, c)` with `b ≠ 0`
  let 𝓕 : Set (Set K) := {Y | ∃ (a b : K) (c : Fin n → K), b ≠ 0 ∧ Y = {x | b * x + a ∈ Ψ c}}
  have hfin : (almostEqualClasses 𝓕).Finite := by
    let Φ (w : Fin 2 ⊕ Fin n → K) : Set K :=
      {x | w (.inl 1) * x + w (.inl 0) ∈ Ψ fun i => w (.inr i)}
    have hΦ : L.DefinableMap K Φ := by fun_prop
    refine (finite_classes_range_of_definableMap h hΦ).subset (image_mono ?_)
    rintro _ ⟨a, b, c, -, rfl⟩
    exact ⟨Sum.elim ![a, b] c, rfl⟩
  refine eventually_add_mem_iff_of_finite_classes (𝓕 := 𝓕) ?_ ?_ hfin ?_ a
  · rintro _ ⟨a, b, c, hb, rfl⟩ b' hb'
    exact ⟨a, b * b', c, mul_ne_zero hb hb', by simp only [Set.mem_ofPred_eq, mul_assoc]⟩
  · rintro _ ⟨a, b, c, hb, rfl⟩ a'
    exact ⟨b * a' + a, b, c, hb, by simp only [Set.mem_ofPred_eq, mul_add, add_assoc]⟩
  · refine ⟨0, 1, c₀, one_ne_zero, Set.ext fun x => ?_⟩
    simpa [Ψ] using hφ () fun _ => x

/-- An infinite field with additional structure is algebraically closed if, for every formula
`φ(x, y)`, the sets `φ(K, c)` fall into only finitely many classes with respect to almost
equality. -/
theorem isAlgClosed_of_forall_finite_classes [Infinite K]
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), (almostEqualClasses
      (range fun c : Fin n → K => {x : K | φ.Realize (Sum.elim (fun _ => x) c)})).Finite) :
    IsAlgClosed K :=
  isAlgClosed_of_isMinimal_of_definesRing K L (isMinimal_of_forall_finite_classes h)

/-- **`d`-minimal fields.** A field with additional structure is minimal if it is `d`-minimal for
some `d`. -/
theorem isMinimal_of_isDMinimal {d : ℕ} (h : IsDMinimal L d K) : L.IsMinimal K :=
  have := h.1
  isMinimal_of_finite_classes (finite_classes_iff_exists_isDMinimal.2 ⟨d, h⟩)

/-- A field with additional structure is algebraically closed if it is `d`-minimal for some `d`. -/
theorem isAlgClosed_of_isDMinimal {d : ℕ} (h : IsDMinimal L d K) : IsAlgClosed K :=
  isAlgClosed_of_isMinimal_of_definesRing K L (isMinimal_of_isDMinimal h)

end Main

end P0095
