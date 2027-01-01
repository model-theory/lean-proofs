module

public import Formalized.P0086.Tame.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.Basic
import Formalized.P0086.Tame.Defect
import Formalized.P0086.Tame.FiniteComplements
import Formalized.P0086.Tame.FiniteQuotients
import Formalized.P0086.Tame.TrivialValuation
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# P0086: counting immediate Artin–Schreier extensions

Let `(K, V)` be a perfect henselian field of characteristic `p`, and let `s` and `u` be
automorphisms of its algebraic closure `Ω` whose common fixed field is `K`. We assume that `u` acts
trivially on the residue field of `Ω` and that every value of `Ω` is a value of `K`. Let `η` and `ξ`
be elements of `Ω` such that `η ^ p - η = 1`, `s η = η + 1`, `u η = η`, `ξ ^ p - ξ ∈ K`, and
`u ξ ≠ ξ`. We show that `K` has exactly `p` immediate Galois extensions of degree `p` in `Ω`, namely
the fields `K(i η + ξ)` for `i` in the prime field
(`P0086.Tame.ncard_setOf_isImmediate`). So `K` is not tame (`P0086.Tame.not_isTame_of_generators`).
-/

@[expose] public section

open IntermediateField IsLocalRing Module ValuationSubring

universe u

namespace P0086.Tame

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} [Fact p.Prime] [CharP K p]

/-! ### The Artin–Schreier extensions -/

section Classification

variable {s u : Ω ≃ₐ[K] Ω} {η ξ : Ω} {b : K}

omit [Fact p.Prime] [CharP K p] in
/-- Automorphisms fix the elements of the prime field. -/
theorem algEquiv_zmod_apply (g : Ω ≃ₐ[K] Ω) (ι : ZMod p →+* Ω) (c : ZMod p) : g (ι c) = ι c :=
  DFunLike.congr_fun (Subsingleton.elim ((g : Ω →+* Ω).comp ι) ι) c

/-- **The solutions of Artin–Schreier equations.** Let `K` be the common fixed field of `s` and `u`.
Every element `ϑ` such that `ϑ ^ p - ϑ` belongs to `K` is the sum of a multiple of `ξ`, a multiple
of `η`, and an element of `K`, where the factors belong to the prime field. The first factor is `0`
if and only if `u` fixes `ϑ`. -/
theorem exists_eq_add_of_pow_sub
    (hsu : ∀ x : Ω, s x = x → u x = x → x ∈ Set.range (algebraMap K Ω)) (hsη : s η = η + 1)
    (huη : u η = η) (hξ : ξ ^ p - ξ = algebraMap K Ω b) (huξ : u ξ ≠ ξ) (ι : ZMod p →+* Ω) {ϑ : Ω}
    {c : K} (hϑ : ϑ ^ p - ϑ = algebraMap K Ω c) :
    ∃ (l e : ZMod p) (a : K), ϑ = ι l * ξ + ι e * η + algebraMap K Ω a ∧ (l = 0 ↔ u ϑ = ϑ) := by
  have : CharP Ω p := charP_of_injective_ringHom ι.injective p
  have hιp (m : ZMod p) : ι m ^ p = ι m := by rw [← map_pow, ZMod.pow_card]
  -- automorphisms move the solutions by elements of the prime field
  have hmove (g : Ω ≃ₐ[K] Ω) {z : Ω} {d : K} (hz : z ^ p - z = algebraMap K Ω d) :
      ∃ m : ZMod p, g z = z + ι m := by
    obtain ⟨m, hm⟩ := TauCeti.ArtinSchreier.exists_zmod_eq_of_pow_eq_self ι (g z - z) (by
      have h1 : g z ^ p - g z = z ^ p - z := by rw [hz, ← map_pow, ← map_sub, hz, g.commutes]
      rw [sub_pow_char, sub_eq_sub_iff_sub_eq_sub]
      exact h1)
    exact ⟨m, by rw [hm, add_sub_cancel]⟩
  obtain ⟨c₀, hc₀⟩ := hmove u hξ
  have hc₀0 : c₀ ≠ 0 := fun h => huξ (by rw [hc₀, h, map_zero, add_zero])
  obtain ⟨d₀, hd₀⟩ := hmove u hϑ
  let l := d₀ / c₀
  have hl : l * c₀ = d₀ := div_mul_cancel₀ _ hc₀0
  -- the difference is fixed by `u`
  have h1 : (ϑ - ι l * ξ) ^ p - (ϑ - ι l * ξ) =
      algebraMap K Ω (c - (ZMod.castHom (dvd_refl p) K l) * b) := by
    have h2 : algebraMap K Ω (ZMod.castHom (dvd_refl p) K l) = ι l :=
      DFunLike.congr_fun (Subsingleton.elim ((algebraMap K Ω).comp (ZMod.castHom (dvd_refl p) K)) ι)
        l
    rw [sub_pow_char, mul_pow, hιp, map_sub, map_mul, h2, ← hϑ, ← hξ]
    ring
  have hu1 : u (ϑ - ι l * ξ) = ϑ - ι l * ξ := by
    rw [map_sub, map_mul, algEquiv_zmod_apply, hc₀, hd₀, ← hl, map_mul]
    ring
  obtain ⟨e, he⟩ := hmove s h1
  obtain ⟨a, ha⟩ := hsu (ϑ - ι l * ξ - ι e * η)
    (by
      rw [map_sub, he, map_mul, algEquiv_zmod_apply, hsη]
      ring)
    (by rw [map_sub, hu1, map_mul, algEquiv_zmod_apply, huη])
  refine ⟨l, e, a, ?_, ?_⟩
  · rw [ha]
    ring
  · rw [hd₀, add_eq_left, map_eq_zero, ← hl, mul_eq_zero, or_iff_left hc₀0]

/-- The fields `K(i η + ξ)` are Galois extensions of degree `p` on which `u` is not trivial. -/
theorem isGalois_adjoin_add (hη : η ^ p - η = 1) (huη : u η = η)
    (hξ : ξ ^ p - ξ = algebraMap K Ω b) (huξ : u ξ ≠ ξ) (ι : ZMod p →+* Ω) (i : ZMod p) :
    IsGalois K K⟮ι i * η + ξ⟯ ∧ finrank K K⟮ι i * η + ξ⟯ = p ∧
      u (ι i * η + ξ) ≠ ι i * η + ξ := by
  have : CharP Ω p := charP_of_injective_ringHom ι.injective p
  have hιp (m : ZMod p) : ι m ^ p = ι m := by rw [← map_pow, ZMod.pow_card]
  have h0 : u (ι i * η + ξ) ≠ ι i * η + ξ := by
    rw [map_add, map_mul, algEquiv_zmod_apply, huη]
    exact fun h => huξ (add_left_cancel h)
  have h1 : (ι i * η + ξ) ^ p - (ι i * η + ξ) =
      algebraMap K Ω (ZMod.castHom (dvd_refl p) K i + b) := by
    have h2 : algebraMap K Ω (ZMod.castHom (dvd_refl p) K i) = ι i :=
      DFunLike.congr_fun (Subsingleton.elim ((algebraMap K Ω).comp (ZMod.castHom (dvd_refl p) K)) ι)
        i
    have h3 : ι i * η ^ p = ι i * η + ι i := by rw [sub_eq_iff_eq_add.1 hη]; ring
    rw [add_pow_char, mul_pow, hιp, map_add, h2, ← hξ, h3]
    ring
  obtain ⟨h2, h3⟩ := isGalois_adjoin_simple p h1 (by
    rintro ⟨x, hx⟩
    exact h0 (by rw [← hx, u.commutes]))
  exact ⟨h2, h3, h0⟩

end Classification

/-! ### Immediate extensions -/

section Immediate

variable [PerfectField K] {O : ValuationSubring Ω}
  [HenselianLocalRing (O.comap (algebraMap K Ω))] {u : Ω ≃ₐ[K] Ω}
  (hu : ∀ x ∈ O, O.valuation (u x - x) < 1)
  (hval : ∀ x : Ω, ∃ c : K, O.valuation x = O.valuation (algebraMap K Ω c))

omit [HenselianLocalRing (O.comap (algebraMap K Ω))] in
include hu hval in
/-- **Immediate extensions of degree `p`.** Let `E` be a Galois extension of degree `p` on which `u`
is not trivial. Since `u` acts trivially on the residue field of `Ω`, and all values of `Ω` are
values of `K`, every nonzero element of `E` has the leading term of an element of `K`. -/
theorem exists_valuation_sub_lt_of_finrank_eq {E : IntermediateField K Ω} [IsGalois K E]
    (hE : finrank K E = p) {y₀ : Ω} (hy₀ : y₀ ∈ E) (huy : u y₀ ≠ y₀) {x : Ω} (hx : x ∈ E)
    (hx0 : x ≠ 0) : ∃ d : K, O.valuation (x - algebraMap K Ω d) < O.valuation x := by
  have hp : p.Prime := Fact.out
  have : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (by rw [hE]; exact hp.pos)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  let t : E ≃ₐ[K] E := AlgEquiv.restrictNormalHom E u
  have ht (y : E) : ((t y : E) : Ω) = u y := AlgEquiv.restrictNormal_commutes u E y
  have ht1 : t ≠ 1 := fun h => huy (by rw [← ht ⟨y₀, hy₀⟩, h]; rfl)
  have hcard : Nat.card (E ≃ₐ[K] E) = p := by rw [IsGalois.card_aut_eq_finrank, hE]
  -- all automorphisms act trivially on the residue field
  have hgal (g : E ≃ₐ[K] E) (y : E) (hy : (y : Ω) ∈ O) :
      ((g y : E) : Ω) ∈ O ∧ O.valuation (((g y : E) : Ω) - y) < 1 := by
    have h1 : g ∈ Submonoid.powers t := by
      rw [mem_powers_iff_mem_zpowers, zpowers_eq_top_of_prime_card hcard ht1]
      exact Subgroup.mem_top g
    have hO (z z' : Ω) (hz' : z' ∈ O) (h2 : O.valuation (z - z') < 1) : z ∈ O := by
      have h3 := O.toSubring.add_mem ((O.valuation_le_one_iff _).1 h2.le) hz'
      rwa [sub_add_cancel] at h3
    suffices H : ∀ k : ℕ, (((t ^ k) y : E) : Ω) ∈ O ∧
        O.valuation ((((t ^ k) y : E) : Ω) - y) < 1 by
      obtain ⟨k, rfl⟩ := h1
      exact H k
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨hy, by rw [AlgEquiv.one_apply, sub_self, map_zero]; exact zero_lt_one⟩
    | succ k ih =>
      have h2 : O.valuation (((t ((t ^ k) y) : E) : Ω) - (((t ^ k) y : E) : Ω)) < 1 := by
        rw [ht]
        exact hu _ ih.1
      have h3 : O.valuation (((t ((t ^ k) y) : E) : Ω) - y) < 1 := by
        have h4 := Valuation.map_add_lt O.valuation h2 ih.2
        rwa [sub_add_sub_cancel] at h4
      rw [pow_succ']
      exact ⟨hO _ _ hy h3, h3⟩
  -- an element of `K` with the same value
  obtain ⟨c, hc⟩ := hval x
  have hvc : O.valuation (algebraMap K Ω c) ≠ 0 := by
    rw [← hc]
    exact O.valuation.ne_zero_iff.2 hx0
  have hc0 : algebraMap K Ω c ≠ 0 := O.valuation.ne_zero_iff.1 hvc
  let y : E := ⟨x, hx⟩ / algebraMap K E c
  have hy : (y : Ω) = x / algebraMap K Ω c := rfl
  have hyO : (y : Ω) ∈ O := by
    rw [← O.valuation_le_one_iff, hy, map_div₀, hc, div_self hvc]
  -- the residue of the norm is a power of the residue
  have hN : algebraMap K Ω (Algebra.norm K y) = ∏ g : E ≃ₐ[K] E, ((g y : E) : Ω) := by
    have h1 := congrArg (algebraMap E Ω) (Algebra.norm_eq_prod_automorphisms K y)
    rw [map_prod, ← IsScalarTower.algebraMap_apply] at h1
    exact h1
  have hNO : algebraMap K Ω (Algebra.norm K y) ∈ O := by
    rw [hN]
    exact O.toSubring.prod_mem fun g _ => (hgal g y hyO).1
  have hNy : O.valuation (algebraMap K Ω (Algebra.norm K y) - (y : Ω) ^ p) < 1 := by
    have h1 : residue O ⟨algebraMap K Ω (Algebra.norm K y), hNO⟩ = residue O ⟨y, hyO⟩ ^ p := by
      have h2 : (⟨algebraMap K Ω (Algebra.norm K y), hNO⟩ : O) =
          ∏ g : E ≃ₐ[K] E, ⟨((g y : E) : Ω), (hgal g y hyO).1⟩ := Subtype.ext (by
        rw [SubmonoidClass.coe_finsetProd]
        exact hN)
      have h3 (g : E ≃ₐ[K] E) : residue O ⟨((g y : E) : Ω), (hgal g y hyO).1⟩ =
          residue O ⟨y, hyO⟩ := (residue_eq_residue_iff _ _).2 (hgal g y hyO).2
      rw [h2, map_prod, Finset.prod_congr rfl fun g _ => h3 g, Finset.prod_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard]
    rw [← map_pow] at h1
    exact (residue_eq_residue_iff _ _).1 h1
  -- the root of the norm
  have : PerfectRing K p := PerfectField.toPerfectRing p
  obtain ⟨d, hd⟩ := surjective_frobenius K p (Algebra.norm K y)
  rw [frobenius_def] at hd
  have hdy : O.valuation ((y : Ω) - algebraMap K Ω d) < 1 := by
    rw [← hd, map_pow, ← sub_pow_char, map_pow] at hNy
    rw [Valuation.map_sub_swap]
    exact (pow_lt_one_iff_of_nonneg zero_le hp.ne_zero).1 hNy
  refine ⟨c * d, ?_⟩
  have h1 : x - algebraMap K Ω (c * d) = algebraMap K Ω c * (y - algebraMap K Ω d) := by
    rw [map_mul, mul_sub, hy, mul_div_cancel₀ _ hc0]
  rw [h1, map_mul, hc]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hvc) hdy

end Immediate

/-! ### The number of immediate extensions -/

section Count

variable [PerfectField K] {O : ValuationSubring Ω}
  [HenselianLocalRing (O.comap (algebraMap K Ω))] {s u : Ω ≃ₐ[K] Ω}
  (hsu : ∀ x : Ω, s x = x → u x = x → x ∈ Set.range (algebraMap K Ω))
  (hu : ∀ x ∈ O, O.valuation (u x - x) < 1)
  (hval : ∀ x : Ω, ∃ c : K, O.valuation x = O.valuation (algebraMap K Ω c))
  (hres : ∀ c : K, algebraMap K Ω c ∈ O → O.valuation (algebraMap K Ω (c ^ p - c)) < 1)
  {η ξ : Ω} {b : K} (hη : η ^ p - η = 1) (hsη : s η = η + 1) (huη : u η = η)
  (hξ : ξ ^ p - ξ = algebraMap K Ω b) (huξ : u ξ ≠ ξ)

include hsu hu hval hres hη hsη huη hξ huξ

/-- **The immediate Galois extensions of degree `p`** are the extensions of this degree on which `u`
is not trivial. -/
theorem isImmediate_iff_exists_apply_ne {E : IntermediateField K Ω} [IsGalois K E]
    (hE : finrank K E = p) :
    (∃ W : ValuationSubring E, (O.comap (algebraMap K Ω)).IsImmediate W) ↔
      ∃ y ∈ E, u y ≠ y := by
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (by rw [hE]; exact hp.pos)
  have hOE : (O.comap (algebraMap E Ω)).comap (algebraMap K E) = O.comap (algebraMap K Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  constructor
  · rintro ⟨W, hW⟩
    by_contra! H
    have hWO : W = O.comap (algebraMap E Ω) :=
      eq_of_comap_eq (O.comap (algebraMap K Ω)) hW.comap_eq hOE
    subst hWO
    -- the extension contains `η`
    obtain ⟨c, ϑ, hϑ, hϑK⟩ := exists_pow_sub_self_eq (K := K) (L := E) p hE
    have hϑ' : (ϑ : Ω) ^ p - ϑ = algebraMap K Ω c := congrArg Subtype.val hϑ
    let ι : ZMod p →+* Ω := ZMod.castHom (dvd_refl p) Ω
    obtain ⟨l, e, a, h1, h2⟩ := exists_eq_add_of_pow_sub hsu hsη huη hξ huξ ι hϑ'
    rw [h2.2 (H ϑ ϑ.2), map_zero, zero_mul, zero_add] at h1
    have he : e ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at h1
      exact hϑK ⟨a, Subtype.ext h1.symm⟩
    have hιe : ι e ≠ 0 := (_root_.map_ne_zero ι).2 he
    have hιE (m : ZMod p) : ι m ∈ E := by
      have h3 : algebraMap K Ω (ZMod.castHom (dvd_refl p) K m) = ι m := DFunLike.congr_fun
        (Subsingleton.elim ((algebraMap K Ω).comp (ZMod.castHom (dvd_refl p) K)) ι) m
      rw [← h3]
      exact E.algebraMap_mem _
    have hηE : η ∈ E := by
      have h3 : η = (ι e)⁻¹ * (ϑ - algebraMap K Ω a) := by
        rw [h1, add_sub_cancel_right, inv_mul_cancel_left₀ hιe]
      rw [h3]
      exact E.mul_mem (E.inv_mem (hιE e)) (E.sub_mem ϑ.2 (E.algebraMap_mem a))
    -- the residue of `η` does not belong to the prime field
    have hη0 : η ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero, sub_self] at hη
      exact zero_ne_one hη
    have hηO : O.valuation η ≤ 1 := by
      by_contra h3
      rw [not_le] at h3
      have h4 : O.valuation η < O.valuation (η ^ p) := by
        rw [map_pow]
        exact lt_self_pow₀ h3 hp.one_lt
      have h5 : O.valuation (η ^ p - η) = O.valuation (η ^ p) :=
        Valuation.map_sub_eq_of_lt_left _ h4
      rw [hη, map_one, map_pow] at h5
      exact (one_lt_pow₀ h3 hp.ne_zero).ne h5
    obtain ⟨d, hd⟩ := hW.exists_valuation_sub_lt (y := ⟨η, hηE⟩)
      fun h => hη0 (congrArg Subtype.val h)
    rw [O.valuation_comap_lt_iff, map_sub, ← IsScalarTower.algebraMap_apply] at hd
    have hd' : O.valuation (η - algebraMap K Ω d) < 1 := hd.trans_le hηO
    have hdO : algebraMap K Ω d ∈ O := by
      have h3 := O.toSubring.sub_mem ((O.valuation_le_one_iff _).1 hηO)
        ((O.valuation_le_one_iff _).1 hd'.le)
      rwa [sub_sub_cancel] at h3
    have h3 : O.valuation ((η - algebraMap K Ω d) ^ p - (η - algebraMap K Ω d)) < 1 := by
      refine Valuation.map_sub_lt _ ?_ hd'
      rw [map_pow]
      exact pow_lt_one₀ zero_le hd' hp.ne_zero
    have h4 := Valuation.map_add_lt _ h3 (hres d hdO)
    have h5 : (η - algebraMap K Ω d) ^ p - (η - algebraMap K Ω d) +
        algebraMap K Ω (d ^ p - d) = 1 := by
      rw [sub_pow_char, map_sub, map_pow, ← hη]
      ring
    rw [h5, map_one] at h4
    exact lt_irrefl _ h4
  · rintro ⟨y₀, hy₀, huy⟩
    refine ⟨O.comap (algebraMap E Ω), .of_forall_exists hOE fun x hx => ?_⟩
    obtain ⟨d, hd⟩ := exists_valuation_sub_lt_of_finrank_eq hu hval hE hy₀ huy x.2
      fun h => hx (Subtype.ext h)
    exact ⟨d, (O.valuation_comap_lt_iff (algebraMap E Ω)).2 hd⟩

/-- **The number of immediate extensions.** The field `K` has exactly `p` immediate Galois
extensions of degree `p` in `Ω`. -/
theorem ncard_setOf_isImmediate : {E : IntermediateField K Ω | IsGalois K E ∧ finrank K E = p ∧
    ∃ W : ValuationSubring E, (O.comap (algebraMap K Ω)).IsImmediate W}.ncard = p := by
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  let ι : ZMod p →+* Ω := ZMod.castHom (dvd_refl p) Ω
  have hιK (m : ZMod p) : algebraMap K Ω (ZMod.castHom (dvd_refl p) K m) = ι m :=
    DFunLike.congr_fun (Subsingleton.elim ((algebraMap K Ω).comp (ZMod.castHom (dvd_refl p) K)) ι) m
  have hιE (E : IntermediateField K Ω) (m : ZMod p) : ι m ∈ E := by
    rw [← hιK]
    exact E.algebraMap_mem _
  let E (i : ZMod p) : IntermediateField K Ω := K⟮ι i * η + ξ⟯
  have hmem (i : ZMod p) : ι i * η + ξ ∈ E i := mem_adjoin_simple_self K _
  have hE (i : ZMod p) := isGalois_adjoin_add hη huη hξ huξ ι i
  -- the fields are different
  have hinj : Function.Injective E := by
    intro i j hij
    by_contra hne
    have h1 : ι j * η + ξ ∈ E i := hij ▸ hmem j
    have h2 : ι (i - j) ≠ 0 := (_root_.map_ne_zero ι).2 (sub_ne_zero.2 hne)
    have h3 : η ∈ E i := by
      have h4 : η = (ι (i - j))⁻¹ * (ι i * η + ξ - (ι j * η + ξ)) := by
        rw [map_sub, show ι i * η + ξ - (ι j * η + ξ) = (ι i - ι j) * η by ring, ← map_sub,
          inv_mul_cancel_left₀ h2]
      rw [h4]
      exact (E i).mul_mem ((E i).inv_mem (hιE _ _)) ((E i).sub_mem (hmem i) h1)
    have hηK : η ∉ Set.range (algebraMap K Ω) := by
      rintro ⟨x, hx⟩
      have h4 : s η = η := by rw [← hx, s.commutes]
      rw [hsη, add_eq_left] at h4
      exact one_ne_zero h4
    obtain ⟨-, h4⟩ := isGalois_adjoin_simple p (b := 1) (hη.trans (map_one _).symm) hηK
    have : FiniteDimensional K (E i) :=
      FiniteDimensional.of_finrank_pos (by rw [(hE i).2.1]; exact hp.pos)
    have h5 : K⟮η⟯ = E i :=
      eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 h3) (h4.trans (hE i).2.1.symm)
    have h6 : K⟮η⟯ ≤ fixedField (Subgroup.zpowers u) :=
      adjoin_simple_le_iff.2 (mem_fixedField_zpowers_iff.2 huη)
    exact (hE i).2.2 (mem_fixedField_zpowers_iff.1 (h6 (h5 ▸ hmem i)))
  have hrange : {E : IntermediateField K Ω | IsGalois K E ∧ finrank K E = p ∧
      ∃ W : ValuationSubring E, (O.comap (algebraMap K Ω)).IsImmediate W} = Set.range E := by
    ext F
    constructor
    · rintro ⟨hF, hFp, hFW⟩
      obtain ⟨y, hyF, huy⟩ :=
        (isImmediate_iff_exists_apply_ne hsu hu hval hres hη hsη huη hξ huξ hFp).1 hFW
      have : FiniteDimensional K F := FiniteDimensional.of_finrank_pos (by rw [hFp]; exact hp.pos)
      obtain ⟨c, ϑ, hϑ, hϑK⟩ := exists_pow_sub_self_eq (K := K) (L := F) p hFp
      have hϑ' : (ϑ : Ω) ^ p - ϑ = algebraMap K Ω c := congrArg Subtype.val hϑ
      have hϑK' : (ϑ : Ω) ∉ Set.range (algebraMap K Ω) := by
        rintro ⟨x, hx⟩
        exact hϑK ⟨x, Subtype.ext hx⟩
      -- the extension is generated by the root
      have h1 : K⟮(ϑ : Ω)⟯ = F := eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 ϑ.2)
        ((isGalois_adjoin_simple p hϑ' hϑK').2.trans hFp.symm)
      have h2 : u ϑ ≠ ϑ := by
        intro h3
        have h4 : K⟮(ϑ : Ω)⟯ ≤ fixedField (Subgroup.zpowers u) :=
          adjoin_simple_le_iff.2 (mem_fixedField_zpowers_iff.2 h3)
        exact huy (mem_fixedField_zpowers_iff.1 (h4 (h1.ge hyF)))
      obtain ⟨l, e, a, h3, h4⟩ := exists_eq_add_of_pow_sub hsu hsη huη hξ huξ ι hϑ'
      have hl : ι l ≠ 0 := (_root_.map_ne_zero ι).2 fun h5 => h2 (h4.1 h5)
      refine ⟨e / l, ?_⟩
      have : FiniteDimensional K F := FiniteDimensional.of_finrank_pos (by rw [hFp]; exact hp.pos)
      refine eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 ?_) ((hE _).2.1.trans hFp.symm)
      have h5 : ι (e / l) * η + ξ = (ι l)⁻¹ * (ϑ - algebraMap K Ω a) := by
        rw [h3, map_div₀]
        field_simp
        ring
      rw [h5]
      exact F.mul_mem (F.inv_mem (hιE F l)) (F.sub_mem ϑ.2 (F.algebraMap_mem a))
    · rintro ⟨i, rfl⟩
      have := (hE i).1
      exact ⟨(hE i).1, (hE i).2.1,
        (isImmediate_iff_exists_apply_ne hsu hu hval hres hη hsη huη hξ huξ (hE i).2.1).2
          ⟨_, hmem i, (hE i).2.2⟩⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_zmod]

/-- The field `K` is not tame. -/
theorem not_isTame_of_generators : ¬ (O.comap (algebraMap K Ω)).IsTame := by
  have hp : p.Prime := Fact.out
  intro hT
  have h1 := ncard_setOf_isImmediate hsu hu hval hres hη hsη huη hξ huξ
  obtain ⟨E, hE, hEp, W, hW⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h1]; exact hp.ne_zero)
  have : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (by rw [hEp]; exact hp.pos)
  have h2 := (isTame_iff.1 hT).2.1.isAlgebraicallyMaximal E W hW
  have h3 : finrank K E = 1 := finrank_eq_one_iff_of_ne_zero' (1 : E) one_ne_zero |>.2 fun x => by
    obtain ⟨c, hc⟩ := h2 x
    exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
  exact hp.one_lt.ne (h3.symm.trans hEp)

end Count

end P0086.Tame
