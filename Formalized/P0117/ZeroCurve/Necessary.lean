module

public import Formalized.P0117.ZeroCurve.FirstIntegral
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.Common.AlgebraicTuple
import Formalized.Common.FiniteBlock
import Formalized.Common.Monster.Closure
import Formalized.P0117.Scheme
import Formalized.P0117.Solutions
import Formalized.P0117.ZeroCurve.Construction
import Formalized.P0117.ZeroCurve.GenericType

/-!
# P0117: vector fields with a first integral do not have a minimal generic type

Let `k` be an algebraically closed field of characteristic zero, and let `D` be a rational vector
field on a surface over `k`.

* `P0117.HasMinimalGenericType.mem_range`: if the generic type of `D` is minimal, then `D` has no
  nonconstant rational first integrals. This is the remark after Theorem 7.1 of the paper on P0117,
  for surfaces.
* `P0117.exists_smul_hasMinimalGenericType_iff`: together with this theorem it gives an equivalence.
  Some multiple of a rational vector field by a rational function has a minimal generic type if and
  only if the vector field has no nonconstant rational first integrals.

## The proof

Let `z` be a nonconstant rational first integral, let `a` be a generic solution, and let `c` be the
value of `z` at `a`. This is a constant that is not algebraic over `k`. The formula that says that
`z` has the value `c` divides over `k`, because `c` has infinitely many conjugates over `k` and `z`
has only one value at each point (`P0117.typeDivides_of_notMem_acl`). So the type of `a` over `k`
and `c` forks over `k`. It is not algebraic, because the transcendence degree of the field of
rational functions is two.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v

namespace P0117

/-! ### A definable element gives a formula that divides -/

/-- Let `c` be an element of `B` that is not algebraic over the subset `C` of `B`, and let `φ(x; y)`
be a formula with parameters from `C` that is satisfied by at most one `y` for every `x`. If the
tuple `a` satisfies `φ(x; c)`, then the type of `a` over `B` divides over `C`. -/
theorem typeDivides_of_notMem_acl {L : Language.{0, 0}} {M : Type u} [L.Structure M] {B C : Set M}
    {c : M} (hc : c ∉ L.acl M C) (hcB : c ∈ B) (hCB : C ⊆ B) {α : Type*} [Finite α] {a : α → M}
    (φ : L.Formula (α ⊕ (C ⊕ Unit)))
    (ha : φ.Realize (Sum.elim a (Sum.elim (fun c : C => (c : M)) fun _ => c)))
    (hφ : ∀ (x : α → M) (y y' : M),
      φ.Realize (Sum.elim x (Sum.elim (fun c : C => (c : M)) fun _ => y)) →
        φ.Realize (Sum.elim x (Sum.elim (fun c : C => (c : M)) fun _ => y')) → y = y') :
    L.TypeDivides a B C := by
  have : Nonempty M := ⟨c⟩
  obtain ⟨κ, hκ, hκM⟩ : ∃ κ : Cardinal.{u}, ℵ₀ ≤ κ ∧ #M < κ :=
    ⟨Order.succ (max ℵ₀ #M), (le_max_left _ _).trans (Order.le_succ _),
      Order.lt_succ_of_le (le_max_right _ _)⟩
  obtain ⟨𝕄, _, ⟨j⟩, h𝕄⟩ := exists_isMonster.{0, 0, u, 0} (L := L) M κ
  have hC : #(j '' C) < κ := (mk_image_le.trans (mk_set_le C)).trans_lt hκM
  have horbit : {d | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ y ∈ j '' C, σ y = y) ∧ σ (j c) = d}.Infinite := fun hfin =>
    hc (j.mem_acl_image_iff.1 ((h𝕄.mem_acl_iff_finite_orbit hκ hC).2 hfin))
  choose σ hσC hσ using fun i : ℕ => (horbit.natEmbedding _ i).2
  obtain ⟨n, r, ψ, -, hψ⟩ := φ.exists_fin_realize_iff
  -- the property of `φ` holds in the elementary extension, too
  have hφ' (x : α → 𝕄) (y y' : 𝕄)
      (h : φ.Realize (Sum.elim x (Sum.elim (fun c : C => j c) fun _ => y)))
      (h' : φ.Realize (Sum.elim x (Sum.elim (fun c : C => j c) fun _ => y'))) : y = y' := by
    by_contra hne
    let ρ (i : Fin 2) : α ⊕ (C ⊕ Unit) → C ⊕ (α ⊕ Fin 2) :=
      Sum.elim (fun i => .inr (.inl i)) (Sum.elim .inl fun _ => .inr (.inr i))
    have hρ {N : Type u} (e : C → N) (z : α ⊕ Fin 2 → N) (i : Fin 2) : Sum.elim e z ∘ ρ i =
        Sum.elim (fun i => z (.inl i)) (Sum.elim e fun _ => z (.inr i)) := by
      funext q
      rcases q with q | q | q <;> rfl
    let χ : L.Formula (C ⊕ (α ⊕ Fin 2)) := φ.relabel (ρ 0) ⊓ (φ.relabel (ρ 1) ⊓
      ((Term.var (.inr (.inr 0))).equal (Term.var (.inr (.inr 1)))).not)
    obtain ⟨z, hz⟩ := (j.sameType fun c : C => (c : M)).symm.exists_forall_realize_sumElim {χ}
      (x := Sum.elim x ![y, y']) (by
        intro χ' hχ'
        rw [Finset.mem_singleton.1 hχ', Formula.realize_inf, Formula.realize_inf,
          Formula.realize_relabel, Formula.realize_relabel, Formula.realize_not,
          Formula.realize_equal, hρ, hρ]
        exact ⟨h, h', hne⟩)
    have h1 := hz χ (Finset.mem_singleton_self χ)
    rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel,
      Formula.realize_not, Formula.realize_equal, hρ, hρ] at h1
    exact h1.2.2 (hφ _ _ _ h1.1 h1.2.1)
  -- so the formulas with the conjugates of `c` are pairwise inconsistent
  let b : Fin n → M := Sum.elim (fun c : C => (c : M)) (fun _ : Unit => c) ∘ r
  have hb (i : ℕ) : σ i ∘ j ∘ b = Sum.elim (fun c : C => j c) (fun _ => σ i (j c)) ∘ r :=
    funext fun q => by
      change σ i (j (Sum.elim _ _ (r q))) = Sum.elim _ _ (r q)
      rcases r q with d | d
      · exact hσC i (j d) ⟨d, d.2, rfl⟩
      · rfl
  refine ⟨n, ψ, b, fun q => ?_, (hψ M _ _).1 ha, 𝕄, inferInstance, j, 2, fun i => σ i ∘ j ∘ b,
    fun i => ?_, fun S hS => ?_⟩
  · change Sum.elim _ _ (r q) ∈ B
    rcases r q with d | d
    · exact hCB d.2
    · exact hcB
  · have := ((σ i).sameType (Sum.elim (j ∘ b) fun y : j '' C => (y : 𝕄))).symm
    rwa [Sum.comp_elim, show σ i ∘ (fun y : j '' C => (y : 𝕄)) = fun y : j '' C => (y : 𝕄) from
      funext fun y => hσC i y y.2] at this
  · obtain ⟨i, i', hne, rfl⟩ := Finset.card_eq_two.1 hS
    rintro ⟨x, hx⟩
    have h₁ : ψ.Realize (Sum.elim x (σ i ∘ j ∘ b)) := hx i (by simp)
    have h₂ : ψ.Realize (Sum.elim x (σ i' ∘ j ∘ b)) := hx i' (by simp)
    rw [hb, ← hψ] at h₁ h₂
    have h₃ := hφ' x _ _ h₁ h₂
    exact hne ((horbit.natEmbedding _).injective (Subtype.ext ((hσ i).symm.trans
      (h₃.trans (hσ i')))))

/-! ### First integrals -/

section FirstIntegral

open MvPolynomial

variable {k : Type v} {F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  {D : Derivation k F F}

/-- **Vector fields with a first integral do not have a minimal generic type.** Let the field `F` of
transcendence degree two over `k` be generated by finitely many elements. If the generic type of the
derivation `D` of `F` is minimal, then all constants of `D` are in `k`. -/
theorem HasMinimalGenericType.mem_range (hF : Algebra.trdeg k F = 2) {n : ℕ} {g : Fin n → F}
    (hg : IntermediateField.adjoin k (Set.range g) = ⊤) (h : HasMinimalGenericType.{u} D) {z : F}
    (hz : D z = 0) : z ∈ (algebraMap k F).range := by
  by_contra hzk
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨𝕌, _, _, δ, a, hδ, ha⟩ := exists_isSolution D
  let _ := diffStructure (δ.restrictScalars ℤ)
  have _ : IsAlgClosed 𝕌 := hδ.isAlgClosed
  let C : Set 𝕌 := Set.range (algebraMap k 𝕌)
  have hzk' : a z ∉ (⊥ : IntermediateField k 𝕌) := fun hmem => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
    exact hzk ⟨c, a.injective ((a.commutes c).trans hc)⟩
  -- the value of `z` is not algebraic over `k`
  have hc : a z ∉ diffLang.acl 𝕌 C := fun hmem => by
    have hbot : algebraicClosure k 𝕌 = ⊥ :=
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k 𝕌)
    have _ : IsAlgClosed (⊥ : IntermediateField k 𝕌) :=
      hbot ▸ (algebraicClosure.isAlgClosure k 𝕌).isAlgClosed
    have hst : Stable δ (⊥ : IntermediateField k 𝕌) := fun x hx => by
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
      rw [δ.map_algebraMap]
      exact zero_mem _
    obtain ⟨S, hS, hfin, hxS⟩ := exists_finite_definable_of_mem_acl (a := fun _ : Fin 1 => a z)
      fun _ => hmem
    have hC : C ⊆ (⊥ : IntermediateField k 𝕌) := fun _ ⟨c, hc⟩ =>
      hc ▸ (⊥ : IntermediateField k 𝕌).algebraMap_mem c
    exact hzk' (mem_of_isAlgebraicOver hδ hst (x := fun _ : Fin 1 => a z)
      ⟨S, hS.mono hC, hfin, hxS⟩ 0)
  -- a formula that says that the quotient `z` of two polynomials has the value `y`
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k g z).1
    (hg ▸ IntermediateField.mem_top)
  have hQ : aeval g Q ≠ 0 := fun h0 => hzk ⟨0, by rw [hPQ, h0, div_zero, map_zero]⟩
  obtain ⟨s, hs⟩ := exists_term_aeval.{u} P
  obtain ⟨t, ht⟩ := exists_term_aeval.{u} Q
  let ρ : k ⊕ Fin n → Fin n ⊕ (C ⊕ Unit) :=
    Sum.elim (fun c => .inr (.inl ⟨algebraMap k 𝕌 c, c, rfl⟩)) .inl
  have hρ (x : Fin n → 𝕌) (y : 𝕌) : Sum.elim x (Sum.elim (fun c : C => (c : 𝕌)) fun _ => y) ∘ ρ =
      Sum.elim (algebraMap k 𝕌) x := funext fun q => by rcases q with q | q <;> rfl
  let φ : diffLang.Formula (Fin n ⊕ (C ⊕ Unit)) :=
    ((t.relabel ρ).equal (Term.ofPoly 0 fun i : Empty => i.elim)).not ⊓
      (s.relabel ρ).equal (Term.ofPoly (.of 0 * .of 1) ![.var (.inr (.inr ())), t.relabel ρ])
  have hφ (x : Fin n → 𝕌) (y : 𝕌) :
      φ.Realize (Sum.elim x (Sum.elim (fun c : C => (c : 𝕌)) fun _ => y)) ↔
        aeval x Q ≠ 0 ∧ aeval x P = y * aeval x Q := by
    rw [Formula.realize_inf, Formula.realize_not, Formula.realize_equal, Formula.realize_equal,
      Term.realize_relabel, Term.realize_relabel, hρ, hs 𝕌 (δ.restrictScalars ℤ),
      ht 𝕌 (δ.restrictScalars ℤ), realize_ofPoly, realize_ofPoly, map_zero, map_mul,
      FreeCommRing.lift_of, FreeCommRing.lift_of]
    change _ ∧ _ = y * (t.relabel ρ).realize _ ↔ _
    rw [Term.realize_relabel, hρ, ht 𝕌 (δ.restrictScalars ℤ)]
  have hag (R : MvPolynomial (Fin n) k) : aeval (a ∘ g) R = a (aeval g R) :=
    (MvPolynomial.comp_aeval_apply g a R).symm
  -- so the type of the solution over this value divides over `k`
  obtain ⟨m, ψ, b, hb, hψ, hdiv⟩ := typeDivides_of_notMem_acl (B := insert (a z) C) hc
    (Set.mem_insert _ _) (Set.subset_insert _ _) (a := a ∘ g) φ ((hφ _ _).2 ⟨by
      rw [hag]
      exact fun h0 => hQ (a.injective (h0.trans (map_zero a).symm)), by
      rw [hag, hag, ← map_mul, hPQ, div_mul_cancel₀ _ hQ]⟩) fun x y y' h h' => by
        rw [hφ] at h h'
        exact mul_right_cancel₀ h.1 (h.2.symm.trans h'.2)
  obtain ⟨S, hS, hfin, haS⟩ := (h 𝕌 δ hδ n g hg a ha).2 _ (Set.subset_insert _ _)
    ⟨m, ψ, b, hb, hψ, hdiv.forks⟩
  -- but it is not algebraic
  let K := acl (IntermediateField.adjoin k {a z})
  have hK : Stable δ K := by
    refine Stable.acl (stable_adjoin fun y hy => ?_)
    rw [Set.mem_singleton_iff.1 hy, ha, hz, map_zero]
    exact zero_mem _
  have h1 (i : Fin n) : a (g i) ∈ K := by
    refine mem_of_isAlgebraicOver hδ hK (x := a ∘ g) ⟨S, hS.mono ?_, hfin, haS⟩ i
    rintro _ (rfl | ⟨c, rfl⟩)
    · exact le_acl (IntermediateField.mem_adjoin_simple_self k _)
    · exact K.algebraMap_mem c
  refine not_fieldRange_le_acl hF a z ?_
  have h2 : (⊤ : IntermediateField k F) ≤ K.comap a := by
    rw [← hg, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i
  rintro _ ⟨f, rfl⟩
  exact h2 (IntermediateField.mem_top (x := f))

end FirstIntegral

/-! ### Foliations on surfaces -/

open AlgebraicGeometry CategoryTheory

/-- The field of rational functions on a scheme that is locally of finite type over a field is
generated by finitely many elements. -/
theorem exists_adjoin_functionField_eq_top {k : Type u} [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ (n : ℕ) (g : Fin n → X.functionField), IntermediateField.adjoin k (Set.range g) = ⊤ := by
  let _ (U : X.Opens) : Algebra k Γ(X, U) := Scheme.algebraOfOver X k U
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  replace hV : IsAffineOpen V := hV
  have _ := isScalarTower_functionField (k := k) V
  have _ := functionField_isFractionRing_of_isAffineOpen X V hV
  have _ : Algebra.FiniteType k Γ(X, V) :=
    TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType k X ⟨V, hV⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k Γ(X, V))
  let ι : Γ(X, V) →ₐ[k] X.functionField := IsScalarTower.toAlgHom k _ _
  refine ⟨n, fun i => ι (f (.X i)), eq_top_iff.2 fun z _ => ?_⟩
  have h1 (y : Γ(X, V)) : ι y ∈ IntermediateField.adjoin k (Set.range fun i => ι (f (.X i))) := by
    obtain ⟨P, rfl⟩ := hf y
    have h2 : ι (f P) = MvPolynomial.aeval (fun i => ι (f (.X i))) P :=
      DFunLike.congr_fun (MvPolynomial.aeval_unique (ι.comp f)) P
    rw [h2]
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, V)) z
  exact div_mem (h1 p) (h1 q)

/-- **Which foliations are defined by vector fields with a minimal generic type.** A rational vector
field on a surface has a multiple with a minimal generic type if and only if it has no nonconstant
rational first integrals. -/
theorem exists_smul_hasMinimalGenericType_iff {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (v : Derivation k X.functionField X.functionField) :
    (∃ f : X.functionField, f ≠ 0 ∧ HasMinimalGenericType.{u} (f • v)) ↔
      ∀ z, v z = 0 → z ∈ Set.range (algebraMap k X.functionField) := by
  refine ⟨fun ⟨f, _, hf⟩ z hz => ?_, exists_smul_hasMinimalGenericType X hX v⟩
  obtain ⟨n, g, hg⟩ := exists_adjoin_functionField_eq_top (k := k) X
  refine hf.mem_range (trdeg_functionField_eq_two hX) hg ?_
  change f * v z = 0
  rw [hz, mul_zero]

end P0117
