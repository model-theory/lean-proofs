module

public import Formalized.P0086.Tame.Saturation
import Formalized.Common.HahnField.RelClosed
import Formalized.Common.ValuedExtension

/-!
# P0086: embeddings of finitely generated subfields

Let `(U, W)` be a saturated valued field, let `(E, V)` be a small valued field, let `a` be an
element of `E`, and suppose that the image of `a` under every embedding of the valued field `E` into
`U` that extends a given map satisfies a formula. We show that `E` has a finite subset `B` such that
the same is true for the embeddings of all subfields that contain `a` and `B`
(`P0086.Tame.exists_finite_forall_realize`).

We also show that an immediate extension has a sort map to `U` that is followed by a given embedding
of the smaller field (`P0086.Tame.exists_isSortMap_of_immediate`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language HahnField IsLocalRing MvPolynomial TauCeti
  ValuationSubring

universe u v w

namespace P0086.Tame

/-! ### Finite parts -/

section Finite

variable {U : Type w} [Field U] {W : ValuationSubring U} {κ : Cardinal.{w}}

/-- **Embeddings and finite sets.** Let `(U, W)` be `κ`-saturated, let `(E, V)` be a valued field
with fewer than `κ` elements, let `h₀` be a homomorphism from a subfield of `E` to `U`, and let `χ`
be a formula with parameters from this subfield. Suppose that the image of the tuple `a` satisfies
`χ` for every embedding of the valued field `E` into `U` that extends `h₀`. Then there is a finite
set `B` such that the image of `a` satisfies `χ` for every embedding of a subfield `E₁` that
contains `a`, `B`, and the given subfield. -/
theorem exists_finite_forall_realize (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) {M : Type v} {E : Type u} [Field M] [Field E] (hE : lift.{w} #E < lift.{u} κ)
    {V : ValuationSubring E} {i : M →+* E} {h₀ : M →+* U} {α β : Type*} {a : α → E}
    (χ : valLang.Formula (α ⊕ β)) (z : β → M)
    (h : ∀ g : E →+* U, (∀ c, g (i c) = h₀ c) → W.comap g = V →
      W.Realize χ (Sum.elim (g ∘ a) (h₀ ∘ z))) :
    ∃ B : Set E, B.Finite ∧ ∀ (E₁ : Subfield E) (g : E₁ →+* U), (∀ b ∈ B, b ∈ E₁) →
      (∀ c, ∃ hc : i c ∈ E₁, g ⟨i c, hc⟩ = h₀ c) → W.comap g = V.comap E₁.subtype →
        ∀ ha : ∀ k, a k ∈ E₁, W.Realize χ (Sum.elim (fun k => g ⟨a k, ha k⟩) (h₀ ∘ z)) := by
  classical
  let := W.valStructure
  by_contra! H
  have hM := lift_mk_lt_of_injective i.injective hE
  let Λ := (M ⊕ {P : MvPolynomial E ℤ // aeval id P = 0}) ⊕ (E ⊕ Unit)
  let T (k : Λ) (u : E → U) : Prop := k.elim
    (Sum.elim (fun c => u (i c) = h₀ c)
      fun P : {P : MvPolynomial E ℤ // aeval id P = 0} => aeval u P.1 = 0)
    (Sum.elim (fun y => W.valuation (u y) ≤ 1 ↔ V.valuation y ≤ 1)
      fun _ => ¬ W.Realize χ (Sum.elim (u ∘ a) (h₀ ∘ z)))
  -- the conditions are expressed by formulas
  have hT (k : Λ) : ∃ θ : valLang.Formula (M ⊕ E), ∀ u : E → U,
      θ.Realize (Sum.elim h₀ u) ↔ T k u := by
    rcases k with (c | P) | (y | y)
    · refine ⟨(Term.var (Sum.inr (i c))).equal (Term.var (Sum.inl c)), fun u => ?_⟩
      simp [T]
    · obtain ⟨θ, hθ⟩ := exists_realize_iff_valuation_eq W (rename Sum.inr P.1)
        (0 : MvPolynomial (M ⊕ E) ℤ)
      refine ⟨θ, fun u => (hθ _).trans ?_⟩
      rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr, map_zero, map_zero, W.valuation.zero_iff]
      rfl
    · obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w}
        (X (Sum.inr y)) (1 : MvPolynomial (M ⊕ E) ℤ)
      have h1 (u : E → U) : θ.Realize (Sum.elim h₀ u) ↔ W.valuation (u y) ≤ 1 := by
        refine (hθ U W _).trans ?_
        rw [map_one, map_one, MvPolynomial.aeval_X]
        rfl
      by_cases hy : V.valuation y ≤ 1
      · exact ⟨θ, fun u => (h1 u).trans (iff_true_right hy).symm⟩
      · refine ⟨∼θ, fun u => Formula.realize_not.trans ((h1 u).not.trans ?_)⟩
        exact (iff_false_right hy).symm
    · refine ⟨∼(χ.relabel (Sum.elim (fun k => Sum.inr (a k)) fun b => Sum.inl (z b))), fun u => ?_⟩
      rw [Formula.realize_not, Formula.realize_relabel, Sum.comp_elim]
      rfl
  obtain ⟨u, hu⟩ := hU.exists_forall_of_finset hκ hM hE _ hT fun s => by
    -- the elements of `E` that occur in the conditions
    let B : Finset E := s.toLeft.toRight.biUnion (fun P => P.1.vars) ∪ s.toRight.toLeft
    obtain ⟨E₁, g, hB, hi, hg, ha, hχ⟩ := H B B.finite_toSet
    let w (y : E) : E₁ := if hy : y ∈ E₁ then ⟨y, hy⟩ else 0
    have hw (y : E) (hy : y ∈ E₁) : w y = ⟨y, hy⟩ := dite_eq_left hy
    refine ⟨fun y => g (w y), ?_⟩
    rintro ((c | P) | (y | y)) hk
    · obtain ⟨hc, h1⟩ := hi c
      change g (w (i c)) = h₀ c
      rw [hw _ hc, h1]
    · have h1 : aeval w P.1 = 0 := by
        refine E₁.subtype.injective ?_
        refine (map_aeval_int E₁.subtype w P.1).trans (Eq.trans ?_ (map_zero _).symm)
        refine Eq.trans ?_ P.2
        refine MvPolynomial.hom_congr_vars (f₁ := (aeval (R := ℤ) (E₁.subtype ∘ w)).toRingHom)
          (f₂ := (aeval (R := ℤ) (id : E → E)).toRingHom) (RingHom.ext_int _ _)
          (fun y hy _ => ?_) rfl
        have h2 : y ∈ E₁ := hB y (Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨P, Finset.mem_toRight.2 (Finset.mem_toLeft.2 hk), hy⟩)))
        simp [hw y h2]
      change aeval (g ∘ w) P.1 = 0
      rw [← map_aeval_int, h1, map_zero]
    · have hy : y ∈ E₁ := hB y (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_toLeft.2 (Finset.mem_toRight.2 hk))))
      change W.valuation (g (w y)) ≤ 1 ↔ V.valuation y ≤ 1
      rw [hw y hy, W.valuation_le_one_iff, V.valuation_le_one_iff]
      have h1 : (⟨y, hy⟩ : E₁) ∈ W.comap g ↔ (⟨y, hy⟩ : E₁) ∈ V.comap E₁.subtype := by rw [hg]
      exact h1
    · change ¬ W.Realize χ (Sum.elim (fun k => g (w (a k))) (h₀ ∘ z))
      rw [show (fun k => g (w (a k))) = fun k => g ⟨a k, ha k⟩ from
        funext fun k => congrArg g (hw (a k) (ha k))]
      exact hχ
  obtain ⟨g, hg⟩ := exists_ringHom_eq_of_forall_aeval (u := u) fun P h0 => hu (.inl (.inr ⟨P, h0⟩))
  have hgV : W.comap g = V := by
    ext y
    rw [ValuationSubring.mem_comap, ← W.valuation_le_one_iff, ← V.valuation_le_one_iff, hg]
    exact hu (.inr (.inl y))
  refine hu (.inr (.inr ())) ?_
  have h1 := h g (fun c => (hg _).trans (hu (.inl (.inl c)))) hgV
  rwa [show g ∘ a = u ∘ a from funext fun k => hg (a k)] at h1

end Finite

/-! ### Sort maps for immediate extensions -/

/-- **Sort maps for immediate extensions.** Let `(A, V)` be an immediate extension of a field `C`,
and let `h` be an embedding of the valued field `C` into `(U, W)`. Then there is a sort map from `A`
to `U` that is followed by `h`. -/
theorem exists_isSortMap_of_immediate {C : Type*} {A : Type*} {U : Type*} [Field C] [Field A]
    [Field U] {V : ValuationSubring A} {W : ValuationSubring U} {i : C →+* A} {h : C →+* U}
    (hh : W.comap h = V.comap i)
    (himm : ∀ y : A, y ≠ 0 → ∃ c : C, V.valuation (y - i c) < V.valuation y) :
    ∃ r : A → U, IsSortMap V W r ∧ Follows V W r i h := by
  classical
  have hc' (y : A) : ∃ c : C, (y = 0 → c = 0) ∧
      (y ≠ 0 → V.valuation (y - i c) < V.valuation y) := by
    rcases eq_or_ne y 0 with hy | hy
    · exact ⟨0, fun _ => rfl, fun h => absurd hy h⟩
    · obtain ⟨c, hc⟩ := himm y hy
      exact ⟨c, fun h => absurd h hy, fun _ => hc⟩
  choose c hc0 hc using hc'
  -- the element `c y` has the leading term of `y`
  have hval (y : A) : V.valuation (i (c y)) = V.valuation y := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hc0 0 rfl, map_zero]
    · exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hc y hy)
  have hsub (y : A) (hy : y ∈ V) : V.valuation (i (c y) - y) < 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hc0 0 rfl, map_zero, sub_zero, map_zero]
      exact zero_lt_one
    · rw [Valuation.map_sub_swap]
      exact (hc y hy0).trans_le ((V.valuation_le_one_iff y).2 hy)
  have hle (x y : C) : W.valuation (h x) ≤ W.valuation (h y) ↔
      V.valuation (i x) ≤ V.valuation (i y) := by
    rw [← W.valuation_comap_le_iff, hh, V.valuation_comap_le_iff]
  have heq (x y : C) : W.valuation (h x) = W.valuation (h y) ↔
      V.valuation (i x) = V.valuation (i y) := by
    rw [← W.valuation_comap_eq_iff, hh, V.valuation_comap_eq_iff]
  have hlt (x : C) : W.valuation (h x) < 1 ↔ V.valuation (i x) < 1 := by
    have h1 : W.valuation (h x) < W.valuation (h 1) ↔ V.valuation (i x) < V.valuation (i 1) := by
      rw [← W.valuation_comap_lt_iff, hh, V.valuation_comap_lt_iff]
    simpa using h1
  have hadd {x y : A} (hx : V.valuation x < 1) (hy : V.valuation y < 1) :
      V.valuation (x + y) < 1 := Valuation.map_add_lt _ hx hy
  have hmul {x y : A} (hx : V.valuation x < 1) (hy : y ∈ V) : V.valuation (x * y) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hx ((V.valuation_le_one_iff y).2 hy)
  refine ⟨fun y => h (c y), ⟨?_, fun x y => ?_, fun x y => ?_, fun x y hx hy => ?_,
    fun x y hx hy => ?_, ?_⟩, ⟨fun y => ?_, fun y hy => ?_⟩⟩
  · rw [hc0 0 rfl, map_zero]
  · rw [hle, hval, hval]
  · rw [← map_mul, heq, map_mul, map_mul, hval, hval, hval, map_mul]
  · rw [← map_add, ← map_sub, hlt, map_sub, map_add]
    have h1 := Valuation.map_sub_lt V.valuation (hsub (x + y) (V.toSubring.add_mem hx hy))
      (hadd (hsub x hx) (hsub y hy))
    rwa [show i (c (x + y)) - (x + y) - (i (c x) - x + (i (c y) - y)) =
      i (c (x + y)) - (i (c x) + i (c y)) by ring] at h1
  · rw [← map_mul, ← map_sub, hlt, map_sub, map_mul]
    have hy' : i (c y) ∈ V := by rwa [← V.valuation_le_one_iff, hval, V.valuation_le_one_iff]
    have h1 := Valuation.map_sub_lt V.valuation (hsub (x * y) (V.toSubring.mul_mem hx hy))
      (hadd (hmul (hsub x hx) hy') (hmul (hsub y hy) hx))
    rwa [show i (c (x * y)) - x * y - ((i (c x) - x) * i (c y) + (i (c y) - y) * x) =
      i (c (x * y)) - i (c x) * i (c y) by ring] at h1
  · rw [← map_one h, ← map_sub, hlt, map_sub, map_one]
    exact hsub 1 V.one_mem
  · rw [heq, hval]
  · rw [← map_sub, hlt, map_sub, Valuation.map_sub_swap]
    exact hsub _ hy

end P0086.Tame
