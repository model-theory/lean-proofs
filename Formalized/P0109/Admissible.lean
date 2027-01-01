module

public import Formalized.P0109.DefinableCentralQuotient
public import Formalized.P0109.FiniteProduct
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.GroupTheory.GroupExtension.Pullback
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Groups whose extensions by finite groups have covers by direct products

Let `M` be a structure with a definable linear order, for example a real closed field with
additional structure. Let `K` be a definable group, and let `G` be the quotient of `K` by a finite
normal subgroup. In this file we give conditions on `K` which imply that `G` and all extensions of
`G` by finite groups are definable. A group that satisfies these conditions is called *admissible*.
They are satisfied by the circle group and by many compact simple groups over a real closed field,
and direct products of finitely many admissible groups are admissible.

## The conditions

Let `1 → Γ → E → K → 1` be an extension by a finite group `Γ`. Suppose that there is a homomorphism
`ℓ : K → E` whose values commute with the elements of `Γ` such that the composition `φ : K → E → K`
is surjective and has a finite kernel. Then the homomorphism `(γ,x) ↦ γ ℓ(x)` from the direct
product `Γ × K` to `E` is surjective and has a finite kernel. If in addition `φ` is definable, then
we can construct a definable extension that is equivalent to the given one. The group `K` is
admissible if such a homomorphism `ℓ` exists for all extensions of `K` by finite groups, and if for
every `n ≥ 1` there are only finitely many elements `z` in the centre of `K` with `zⁿ = 1`. By the
first condition, all finite normal subgroups of `K` lie in the centre, and then the second condition
implies that they are definable.

The first condition holds in two cases.

* All extensions of `K` by finite groups are trivial, so that we can choose `ℓ` with `φ(x) = x`.
  This is so for the groups `SU(n,F)`, `Sp(n,F)`, `Spin(n,F)` for `n ≥ 3`, and `Aut(𝕆_F)` over a
  real closed field `F`.
* The group `K` is commutative and divisible. Then we can choose `ℓ` with `φ(x) = xᵐ`, where `m`
  depends on `Γ`. This is proved in the file `Formalized.P0109.DivisibleGroup`.

## Main definitions

* `P0109.IsAdmissible L A κ`: the group `K` with the coordinates `κ` is admissible over the set `A`
  of parameters.

## Main results

* `P0109.IsDefinableGroup.isAdmissible`: a definable group with a finite centre is admissible if all
  its extensions by finite groups are trivial.
* `P0109.IsAdmissible.prod`, `P0109.IsAdmissible.pi`: direct products of finitely many admissible
  groups are admissible.
* `P0109.IsAdmissible.exists_isDefinableQuotient`: let `K` be an admissible group in a real closed
  field, and let `q : K → G` be a surjective homomorphism with a finite kernel. Then `G` and `q` are
  definable for suitable coordinates of the elements of `G`, and every extension of `G` by a finite
  group is equivalent to a definable extension. It is also given by a definable cocycle.
* `P0109.IsAdmissible.hasDefinableModel`, `P0109.IsAdmissible.hasDefinableCocycle`: the same for the
  extensions of `G` if coordinates of the elements of `G` are given. The versions for structures `M`
  with a definable linear order are `P0109.IsAdmissible.hasDefinableModel_of_isDefinableOrder` and
  `P0109.IsAdmissible.hasDefinableCocycle_of_isDefinableOrder`.
* `P0109.IsAdmissible.exists_equiv_extension`: the extensions of `G` by a finite group `Γ` are
  quotients of `Γ × K` by finite subgroups of the centre.

In all these results no additional parameters are needed.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109

variable {L : Language.{u, v}} {M : Type*} [L.Structure M] {A : Set M}

/-! ### Products of definable groups -/

section Product

/-- The direct product of two definable groups is definable. The coordinates of a pair are the
coordinates of its two components. -/
theorem IsDefinableGroup.prod {G K : Type*} [Group G] [Group K] {α β : Type} {ι : G → α → M}
    {κ : K → β → M} (hι : IsDefinableGroup L A ι) (hκ : IsDefinableGroup L A κ) :
    IsDefinableGroup L A fun x : G × K => Sum.elim (ι x.1) (κ x.2) where
  injective x y h := by
    have h1 := Sum.elim_eq_iff.1 h
    exact Prod.ext (hι.injective h1.1) (hκ.injective h1.2)
  definable_mul := by
    obtain ⟨P, hP⟩ : ∃ P, P = {p : (α ⊕ α) ⊕ α → M |
      ∃ x y : G, p = Sum.elim (Sum.elim (ι x) (ι y)) (ι (x * y))} := ⟨_, rfl⟩
    have hP' : L.IsDefinableSetOver A P := hP ▸ hι.definable_mul
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = {p : (β ⊕ β) ⊕ β → M |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
    have hQ' : L.IsDefinableSetOver A Q := hQ ▸ hκ.definable_mul
    have h1 : {p : ((α ⊕ β) ⊕ (α ⊕ β)) ⊕ (α ⊕ β) → M | ∃ x y : G × K, p =
          Sum.elim (Sum.elim (Sum.elim (ι x.1) (κ x.2)) (Sum.elim (ι y.1) (κ y.2)))
            (Sum.elim (ι (x * y).1) (κ (x * y).2))} =
        {p | Sum.elim (Sum.elim (fun i => p (.inl (.inl (.inl i)))) fun i =>
            p (.inl (.inr (.inl i)))) (fun i => p (.inr (.inl i))) ∈ P ∧
          Sum.elim (Sum.elim (fun i => p (.inl (.inl (.inr i)))) fun i =>
            p (.inl (.inr (.inr i)))) (fun i => p (.inr (.inr i))) ∈ Q} := by
      ext p
      simp only [mem_ofPred_eq, hP, hQ, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr, Prod.exists,
        Prod.mk_mul_mk]
      constructor
      · rintro ⟨x, x', y, y', ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
        exact ⟨⟨x, y, ⟨h1, h3⟩, h5⟩, x', y', ⟨h2, h4⟩, h6⟩
      · rintro ⟨⟨x, y, ⟨h1, h3⟩, h5⟩, x', y', ⟨h2, h4⟩, h6⟩
        exact ⟨x, x', y, y', ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    rw [h1]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

/-- The direct product of finitely many definable groups is definable. The coordinates of a family
are the coordinates of its components. -/
theorem IsDefinableGroup.pi {I : Type} [Finite I] {K : I → Type*} [∀ i, Group (K i)]
    {β : I → Type} {κ : ∀ i, K i → β i → M} (hκ : ∀ i, IsDefinableGroup L A (κ i)) :
    IsDefinableGroup L A fun (x : ∀ i, K i) (p : Σ i, β i) => κ p.1 (x p.1) p.2 where
  injective x y h := funext fun i => (hκ i).injective (funext fun b => congrFun h ⟨i, b⟩)
  definable_mul := by
    obtain ⟨P, hP⟩ : ∃ P : ∀ i, Set ((β i ⊕ β i) ⊕ β i → M), ∀ i, P i = {p |
      ∃ x y : K i, p = Sum.elim (Sum.elim (κ i x) (κ i y)) (κ i (x * y))} := ⟨_, fun _ => rfl⟩
    have hP' : ∀ i, L.IsDefinableSetOver A (P i) := fun i => hP i ▸ (hκ i).definable_mul
    have h1 : {p : ((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i) → M | ∃ x y : ∀ i, K i, p =
          Sum.elim (Sum.elim (fun j => κ j.1 (x j.1) j.2) (fun j => κ j.1 (y j.1) j.2))
            (fun j => κ j.1 ((x * y) j.1) j.2)} =
        {p | ∀ i, Sum.elim (Sum.elim (fun b => p (.inl (.inl ⟨i, b⟩))) fun b =>
          p (.inl (.inr ⟨i, b⟩))) (fun b => p (.inr ⟨i, b⟩)) ∈ P i} := by
      ext p
      simp only [mem_ofPred_eq, hP, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply]
      constructor
      · rintro ⟨x, y, ⟨h1, h2⟩, h3⟩ i
        exact ⟨x i, y i, ⟨funext fun b => congrFun h1 ⟨i, b⟩, funext fun b => congrFun h2 ⟨i, b⟩⟩,
          funext fun b => congrFun h3 ⟨i, b⟩⟩
      · intro h
        choose x y h using h
        exact ⟨x, y, ⟨funext fun j => congrFun (h j.1).1.1 j.2,
          funext fun j => congrFun (h j.1).1.2 j.2⟩, funext fun j => congrFun (h j.1).2 j.2⟩
    rw [h1]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    refine .forall_finite fun i => .mem (.const_set (hP' i)) ?_
    fun_prop

end Product

/-! ### Operations with definable quotients -/

namespace IsDefinableQuotient

variable {K K' G G' : Type*} [Group K] [Group K'] [Group G] [Group G'] {α α' β β' : Type}
  {κ : K → β → M} {κ' : K' → β' → M} {ι : G → α → M} {ι' : G' → α' → M}

/-- A definable quotient of a definable quotient of `K` is a definable quotient of `K`. -/
theorem comp [Finite β'] {q' : K' →* G} {q : K →* K'} (hq' : IsDefinableQuotient L A q' κ' ι)
    (hq : IsDefinableQuotient L A q κ κ') : IsDefinableQuotient L A (q'.comp q) κ ι where
  source := hq.source
  surjective := hq'.surjective.comp hq.surjective
  finite_ker :=
    have := hq'.finite_ker
    (finite_preimage hq.finite_ker (toFinite (q'.ker : Set K'))).to_subtype
  injective_target := hq'.injective_target
  definable_map := by
    obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ β' → M | ∃ x : K, p = Sum.elim (κ x) (κ' (q x))} :=
      ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := hR ▸ hq.definable_map
    obtain ⟨T, hT⟩ : ∃ T, T = {p : β' ⊕ α → M | ∃ x : K', p = Sum.elim (κ' x) (ι (q' x))} :=
      ⟨_, rfl⟩
    have hT' : L.IsDefinableSetOver A T := hT ▸ hq'.definable_map
    have h : {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q'.comp q x))} =
        {p | ∃ w : β' → M, Sum.elim (fun b => p (.inl b)) w ∈ R ∧
          Sum.elim w (fun a => p (.inr a)) ∈ T} := by
      ext p
      simp only [mem_ofPred_eq, hR, hT, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨x, h1, h2⟩
        exact ⟨κ' (q x), ⟨x, h1, rfl⟩, q x, rfl, h2⟩
      · rintro ⟨w, ⟨x, h1, h2⟩, y, h3, h4⟩
        obtain rfl : y = q x := hq.injective_target (h3.symm.trans h2)
        exact ⟨x, h1, h4⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

/-- The direct product of two definable quotients is a definable quotient. -/
theorem prodMap {q : K →* G} {q' : K' →* G'} (hq : IsDefinableQuotient L A q κ ι)
    (hq' : IsDefinableQuotient L A q' κ' ι') : IsDefinableQuotient L A (q.prodMap q')
      (fun x => Sum.elim (κ x.1) (κ' x.2)) fun g => Sum.elim (ι g.1) (ι' g.2) where
  source := hq.source.prod hq'.source
  surjective := hq.surjective.prodMap hq'.surjective
  finite_ker := by
    have h1 := hq.finite_ker
    have h2 := hq'.finite_ker
    rw [MonoidHom.ker_prodMap]
    exact Finite.of_equiv _ (Subgroup.prodEquiv _ _).symm.toEquiv
  injective_target g h hgh := by
    have h1 := Sum.elim_eq_iff.1 hgh
    exact Prod.ext (hq.injective_target h1.1) (hq'.injective_target h1.2)
  definable_map := by
    obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := hR ▸ hq.definable_map
    obtain ⟨T, hT⟩ : ∃ T, T = {p : β' ⊕ α' → M | ∃ x : K', p = Sum.elim (κ' x) (ι' (q' x))} :=
      ⟨_, rfl⟩
    have hT' : L.IsDefinableSetOver A T := hT ▸ hq'.definable_map
    have h : {p : (β ⊕ β') ⊕ (α ⊕ α') → M | ∃ x : K × K', p = Sum.elim
          (Sum.elim (κ x.1) (κ' x.2)) (Sum.elim (ι (q.prodMap q' x).1) (ι' (q.prodMap q' x).2))} =
        {p | Sum.elim (fun b => p (.inl (.inl b))) (fun a => p (.inr (.inl a))) ∈ R ∧
          Sum.elim (fun b => p (.inl (.inr b))) (fun a => p (.inr (.inr a))) ∈ T} := by
      ext p
      simp only [mem_ofPred_eq, hR, hT, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr, Prod.exists,
        MonoidHom.coe_prodMap, Prod.map_apply]
      constructor
      · rintro ⟨x, y, ⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨x, h1, h3⟩, y, h2, h4⟩
      · rintro ⟨⟨x, h1, h3⟩, y, h2, h4⟩
        exact ⟨x, y, ⟨h1, h2⟩, h3, h4⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

/-- The direct product of finitely many definable quotients is a definable quotient. -/
theorem piMap {I : Type} [Finite I] {K G : I → Type*} [∀ i, Group (K i)] [∀ i, Group (G i)]
    {α β : I → Type} {κ : ∀ i, K i → β i → M} {ι : ∀ i, G i → α i → M} {q : ∀ i, K i →* G i}
    (hq : ∀ i, IsDefinableQuotient L A (q i) (κ i) (ι i)) :
    IsDefinableQuotient L A (MonoidHom.piMap q)
      (fun (x : ∀ i, K i) (p : Σ i, β i) => κ p.1 (x p.1) p.2)
      fun (g : ∀ i, G i) (p : Σ i, α i) => ι p.1 (g p.1) p.2 where
  source := .pi fun i => (hq i).source
  surjective g := by
    choose x hx using fun i => (hq i).surjective (g i)
    exact ⟨x, funext hx⟩
  finite_ker := by
    have h1 : ∀ i, Finite (q i).ker := fun i => (hq i).finite_ker
    refine ((Set.Finite.pi fun i => toFinite ((q i).ker : Set (K i))).subset
      fun x hx => ?_).to_subtype
    exact fun i _ => congrFun (show MonoidHom.piMap q x = 1 from hx) i
  injective_target g h hgh := funext fun i =>
    (hq i).injective_target (funext fun a => congrFun hgh ⟨i, a⟩)
  definable_map := by
    obtain ⟨R, hR⟩ : ∃ R : ∀ i, Set (β i ⊕ α i → M), ∀ i, R i = {p |
      ∃ x : K i, p = Sum.elim (κ i x) (ι i (q i x))} := ⟨_, fun _ => rfl⟩
    have hR' : ∀ i, L.IsDefinableSetOver A (R i) := fun i => hR i ▸ (hq i).definable_map
    have h : {p : (Σ i, β i) ⊕ (Σ i, α i) → M | ∃ x : ∀ i, K i, p = Sum.elim
          (fun j => κ j.1 (x j.1) j.2) (fun j => ι j.1 (MonoidHom.piMap q x j.1) j.2)} =
        {p | ∀ i, Sum.elim (fun b => p (.inl ⟨i, b⟩)) (fun a => p (.inr ⟨i, a⟩)) ∈ R i} := by
      ext p
      simp only [mem_ofPred_eq, hR, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨x, h1, h2⟩ i
        exact ⟨x i, funext fun b => congrFun h1 ⟨i, b⟩, funext fun a => congrFun h2 ⟨i, a⟩⟩
      · intro h
        choose x h using h
        exact ⟨x, funext fun j => congrFun (h j.1).1 j.2, funext fun j => congrFun (h j.1).2 j.2⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    refine .forall_finite fun i => .mem (.const_set (hR' i)) ?_
    fun_prop

end IsDefinableQuotient

/-! ### Powers -/

namespace IsDefinableGroup

variable {K : Type*} [Group K] {β : Type} [Finite β] {κ : K → β → M}

/-- In a definable group the map `x ↦ xⁿ` is definable. -/
theorem isDefinableSetOver_pow (hκ : IsDefinableGroup L A κ) (n : ℕ) :
    L.IsDefinableSetOver A {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (x ^ n))} := by
  obtain ⟨S, hS⟩ : ∃ S, S = range κ := ⟨_, rfl⟩
  have hS' : L.IsDefinableSetOver A S := hS ▸ hκ.isDefinableSetOver_range
  obtain ⟨O, hO⟩ : ∃ O : Set (β → M), O = {κ 1} := ⟨_, rfl⟩
  have hO' : L.IsDefinableSetOver A O := hO ▸ hκ.isDefinableSetOver_one
  obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hP' : L.IsDefinableSetOver A P := hP ▸ hκ.definable_mul
  induction n with
  | zero =>
    have h : {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (x ^ 0))} =
        {p | (fun b => p (.inl b)) ∈ S ∧ (fun b => p (.inr b)) ∈ O} := by
      ext p
      simp only [mem_ofPred_eq, hS, hO, eq_sumElim_iff, pow_zero, mem_singleton_iff]
      exact ⟨fun ⟨x, h1, h2⟩ => ⟨⟨x, h1.symm⟩, h2⟩, fun ⟨⟨x, h1⟩, h2⟩ => ⟨x, h1.symm, h2⟩⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)
  | succ n ih =>
    obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (x ^ n))} := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := by rwa [hR]
    have h : {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (x ^ (n + 1)))} =
        {p | ∃ w : β → M, Sum.elim (fun b => p (.inl b)) w ∈ R ∧
          Sum.elim (Sum.elim w fun b => p (.inl b)) (fun b => p (.inr b)) ∈ P} := by
      ext p
      simp only [mem_ofPred_eq, hR, hP, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨x, h1, h2⟩
        exact ⟨κ (x ^ n), ⟨x, h1, rfl⟩, x ^ n, x, ⟨rfl, h1⟩, h2.trans (by rw [pow_succ])⟩
      · rintro ⟨w, ⟨x, h1, h2⟩, y, z, ⟨h3, h4⟩, h5⟩
        obtain rfl := hκ.injective (h1.symm.trans h4)
        obtain rfl := hκ.injective (h2.symm.trans h3)
        exact ⟨x, h1, h5.trans (by rw [pow_succ])⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

/-- In a definable group, the elements `z` of the centre with `zⁿ = 1` form a definable set. -/
theorem isDefinableSetOver_center_pow_eq_one (hκ : IsDefinableGroup L A κ) (n : ℕ) :
    L.IsDefinableSetOver A (κ '' {z | z ∈ Subgroup.center K ∧ z ^ n = 1}) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = κ '' (Subgroup.center K : Set K) := ⟨_, rfl⟩
  have hZ' : L.IsDefinableSetOver A Z := hZ ▸ hκ.isDefinableSetOver_center
  obtain ⟨O, hO⟩ : ∃ O : Set (β → M), O = {κ 1} := ⟨_, rfl⟩
  have hO' : L.IsDefinableSetOver A O := hO ▸ hκ.isDefinableSetOver_one
  obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (x ^ n))} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver A R := hR ▸ hκ.isDefinableSetOver_pow n
  have h : κ '' {z | z ∈ Subgroup.center K ∧ z ^ n = 1} =
      {p | p ∈ Z ∧ ∃ w : β → M, w ∈ O ∧ Sum.elim p w ∈ R} := by
    ext p
    simp only [mem_ofPred_eq, hZ, hO, hR, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr,
      mem_singleton_iff]
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, κ 1, rfl, z, rfl, by rw [hz']⟩
    · rintro ⟨⟨z, hz, rfl⟩, w, rfl, x, h1, h2⟩
      obtain rfl := hκ.injective h1
      exact ⟨z, ⟨hz, (hκ.injective h2).symm⟩, rfl⟩
  rw [h]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

end IsDefinableGroup

/-! ### Admissible groups -/

/-- Let `p : D → K` and `q : K → G` be homomorphisms. If `p` has a lift to the pullback of an
extension of `G` along `q`, then `q ∘ p` has a lift to the extension. If the values of the first
lift commute with the elements of the kernel `Γ`, then so do the values of the second. -/
theorem _root_.GroupExtension.exists_lift_of_pullback {Γ E G K D : Type*} [Group Γ] [Group E]
    [Group G] [Group K] [Group D] {S : GroupExtension Γ E G} {q : K →* G} {p : D →* K}
    (h : ∃ ℓ : D →* S.pullbackSubgroup q, (S.pullback q).rightHom.comp ℓ = p ∧
      ∀ x γ, Commute (ℓ x) ((S.pullback q).inl γ)) :
    ∃ ℓ : D →* E, S.rightHom.comp ℓ = q.comp p ∧ ∀ x γ, Commute (ℓ x) (S.inl γ) := by
  obtain ⟨ℓ, rfl, hℓ⟩ := h
  refine ⟨(S.pullbackSnd q).comp ℓ, MonoidHom.ext fun x =>
    DFunLike.congr_fun (S.rightHom_comp_pullbackSnd q) (ℓ x), fun x γ => ?_⟩
  exact DFunLike.congr_fun (S.pullbackSnd_comp_inl q) γ ▸ (hℓ x γ).map (S.pullbackSnd q)

/-- Let `K` be a group whose elements are given by tuples from `M`, by a map `κ : K → (β → M)`. The
group is *admissible* over `A` if it has the following properties.

* The group is definable with parameters from `A`.
* For every `n ≥ 1` there are only finitely many elements `z` of the centre with `zⁿ = 1`.
* Every extension `1 → Γ → E → K → 1` by a finite group `Γ` has a *finite cover by a direct
  product*: there is a homomorphism `ℓ : K → E` whose values commute with the elements of `Γ`, such
  that the composition `K → E → K` is surjective, has a finite kernel, and is definable with
  parameters from `A`.

In the third condition, the homomorphism `(γ,x) ↦ γ ℓ(x)` from `Γ × K` to `E` is surjective, and its
kernel is finite. If all extensions of `K` by finite groups are trivial, then the condition holds
with a homomorphism `ℓ` for which the composition is the identity. If `K` is commutative and
divisible, then we shall find a homomorphism `ℓ` for which the composition is `x ↦ xᵐ`. The
definition mentions only groups `Γ` and `E` in two fixed universes; `P0109.IsAdmissible.exists_lift`
is a statement for all universes. -/
structure IsAdmissible (L : Language.{u, v}) {M : Type*} [L.Structure M] (A : Set M) {K : Type w}
    [Group K] {β : Type} (κ : K → β → M) : Prop where
  /-- The group is definable. -/
  isDefinableGroup : IsDefinableGroup L A κ
  /-- For `n ≥ 1` there are only finitely many elements `z` of the centre with `zⁿ = 1`. -/
  finite_center_pow_eq_one : ∀ n : ℕ, n ≠ 0 → {z | z ∈ Subgroup.center K ∧ z ^ n = 1}.Finite
  /-- Every extension by a finite group has a finite cover by a direct product. -/
  exists_cover : ∀ (Γ : Type) (E : Type w) [Group Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E K), ∃ ℓ : K →* E, (∀ x γ, Commute (ℓ x) (S.inl γ)) ∧
      IsDefinableQuotient L A (S.rightHom.comp ℓ) κ κ

/-- Let `K` be a definable group with a finite centre, and suppose that all extensions of `K` by
finite groups are trivial. Then `K` is admissible. -/
theorem IsDefinableGroup.isAdmissible {K : Type*} [Group K] {β : Type} [Finite β] {κ : K → β → M}
    (hκ : IsDefinableGroup L A κ) (hZ : Finite (Subgroup.center K))
    (hK : HasTrivialFiniteExtensions K) : IsAdmissible L A κ where
  isDefinableGroup := hκ
  finite_center_pow_eq_one n _ := (toFinite (Subgroup.center K : Set K)).subset fun _ hz => hz.1
  exists_cover Γ E _ _ _ S := by
    obtain ⟨s, hs⟩ := hK.exists_splitting S
    have h : S.rightHom.comp s.toMonoidHom = MonoidHom.id K := MonoidHom.ext s.rightHom_splitting
    exact ⟨s.toMonoidHom, hs, h ▸ hκ.isDefinableQuotient_id⟩

namespace IsAdmissible

section Lift

variable {K : Type w} [Group K] {β : Type} {κ : K → β → M}

theorem mono {B : Set M} (hκ : IsAdmissible L A κ) (h : A ⊆ B) : IsAdmissible L B κ where
  isDefinableGroup := hκ.isDefinableGroup.mono h
  finite_center_pow_eq_one := hκ.finite_center_pow_eq_one
  exists_cover Γ E _ _ _ S :=
    let ⟨ℓ, hℓ, h1⟩ := hκ.exists_cover Γ E S
    ⟨ℓ, hℓ, ⟨h1.source.mono h, h1.surjective, h1.finite_ker, h1.injective_target,
      h1.definable_map.mono h⟩⟩

/-- An admissible group has no proper normal subgroup of finite index. -/
theorem eq_top_of_finiteIndex (hκ : IsAdmissible L A κ) (H : Subgroup K) (hN : H.Normal)
    (hF : H.FiniteIndex) : H = ⊤ :=
  eq_top_of_forall_exists_lift (fun Γ E _ _ _ S =>
    let ⟨ℓ, hℓ, h⟩ := hκ.exists_cover Γ E S
    ⟨ℓ, hℓ, h.surjective⟩) H hN hF

/-- All homomorphisms from an admissible group to a finite group are trivial. -/
theorem monoidHom_eq_one (hκ : IsAdmissible L A κ) {Γ : Type*} [Group Γ] [Finite Γ]
    (χ : K →* Γ) : χ = 1 := by
  rw [← MonoidHom.ker_eq_top_iff]
  exact hκ.eq_top_of_finiteIndex _ inferInstance inferInstance

variable {Γ E G : Type*} [Group Γ] [Finite Γ] [Group E] [Group G]

/-- Let `K` be an admissible group, and let `q : K → G` be a homomorphism. For every extension of
`G` by a finite group `Γ` there is a definable surjective homomorphism `φ : K → K` with a finite
kernel such that `q ∘ φ` has a lift to the extension, and such that the values of the lift commute
with the elements of `Γ`. -/
theorem exists_lift (hκ : IsAdmissible L A κ) (S : GroupExtension Γ E G) (q : K →* G) :
    ∃ φ : K →* K, IsDefinableQuotient L A φ κ κ ∧
      ∃ ℓ : K →* E, S.rightHom.comp ℓ = q.comp φ ∧ ∀ x γ, Commute (ℓ x) (S.inl γ) := by
  obtain ⟨Γ', E', _, _, _, S', a, b, hab, hb⟩ := exists_extension_mulEquiv (S.pullback q)
  obtain ⟨ℓ, hℓ, h⟩ := hκ.exists_cover Γ' E' S'
  refine ⟨_, h, GroupExtension.exists_lift_of_pullback
    ⟨b.toMonoidHom.comp ℓ, MonoidHom.ext fun x => hb (ℓ x), fun x γ => ?_⟩⟩
  rw [← hab]
  exact (hℓ x (a γ)).map b

/-- **The structure of the extensions.** Let `K` be an admissible group, and let `q : K → G` be a
surjective homomorphism with a finite kernel. For every extension of `G` by a finite group `Γ` there
are a definable surjective homomorphism `φ : K → K` with a finite kernel and a homomorphism `χ` from
the kernel `N` of `q ∘ φ` to the centre of `Γ` such that the extension is equivalent to

    1 → Γ → (Γ × K) / {(χ(z)⁻¹, z) : z ∈ N} → G → 1. -/
theorem exists_equiv_extension (hκ : IsAdmissible L A κ) {q : K →* G}
    (hq : Function.Surjective q) (hN : Finite q.ker) (S : GroupExtension Γ E G) :
    ∃ φ : K →* K, IsDefinableQuotient L A φ κ κ ∧ ∃ (h : IsCentralQuotient (q.comp φ))
      (χ : (q.comp φ).ker →* Γ) (hχ : ∀ z γ, Commute (χ z) γ),
      Nonempty (S.Equiv (h.extension χ hχ)) := by
  obtain ⟨φ, hφ, ℓ, hℓ, hℓΓ⟩ := hκ.exists_lift S q
  have : Finite (q.comp φ).ker :=
    (finite_preimage hφ.finite_ker (toFinite (q.ker : Set K))).to_subtype
  have h : IsCentralQuotient (q.comp φ) :=
    ⟨hq.comp hφ.surjective, le_center_of_finite hκ.eq_top_of_finiteIndex _⟩
  obtain ⟨χ, hχ, h1⟩ := IsCentralQuotient.exists_eq_inl_of_lift hℓ hℓΓ
  exact ⟨φ, hφ, h, χ, hχ, (h.nonempty_equiv_extension_iff hχ).2 ⟨ℓ, hℓ, hℓΓ, h1⟩⟩

end Lift

/-! ### Products of admissible groups -/

section Product

open GroupExtension

/-- The direct product of two admissible groups is admissible. -/
theorem prod {G K : Type*} [Group G] [Group K] {α β : Type} {ι : G → α → M} {κ : K → β → M}
    (hι : IsAdmissible L A ι) (hκ : IsAdmissible L A κ) :
    IsAdmissible L A fun x : G × K => Sum.elim (ι x.1) (κ x.2) where
  isDefinableGroup := hι.isDefinableGroup.prod hκ.isDefinableGroup
  finite_center_pow_eq_one n hn := by
    refine ((hι.finite_center_pow_eq_one n hn).prod (hκ.finite_center_pow_eq_one n hn)).subset ?_
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    rw [Subgroup.center_prod] at h1
    exact ⟨⟨h1.1, congrArg Prod.fst h2⟩, h1.2, congrArg Prod.snd h2⟩
  exists_cover Γ E _ _ _ S := by
    have hS := hasCentralizingLifts_of_finite
      (eq_top_of_finiteIndex_prod hι.eq_top_of_finiteIndex hκ.eq_top_of_finiteIndex) S
    obtain ⟨φ, hφ, ℓ, hℓ, -⟩ := hι.exists_lift (S.centralizerExtension hS) (MonoidHom.inl G K)
    obtain ⟨φ', hφ', ℓ', hℓ', -⟩ := hκ.exists_lift (S.centralizerExtension hS) (MonoidHom.inr G K)
    obtain ⟨ℓ₁, h1, h2⟩ := exists_lift_of_centralizerExtension hS (q := φ.prodMap φ')
      (exists_lift_prod (range_inl_centralizerExtension_le_center hS) hι.monoidHom_eq_one
        ⟨ℓ, hℓ.trans (MonoidHom.ext fun x => Prod.ext rfl (map_one φ').symm)⟩
        ⟨ℓ', hℓ'.trans (MonoidHom.ext fun x => Prod.ext (map_one φ).symm rfl)⟩)
    exact ⟨ℓ₁, h2, h1 ▸ hφ.prodMap hφ'⟩

/-- The direct product of finitely many admissible groups is admissible. -/
theorem pi {I : Type} [Finite I] {K : I → Type*} [∀ i, Group (K i)] {β : I → Type}
    {κ : ∀ i, K i → β i → M} (hκ : ∀ i, IsAdmissible L A (κ i)) :
    IsAdmissible L A fun (x : ∀ i, K i) (p : Σ i, β i) => κ p.1 (x p.1) p.2 where
  isDefinableGroup := .pi fun i => (hκ i).isDefinableGroup
  finite_center_pow_eq_one n hn := by
    refine (Set.Finite.pi fun i => (hκ i).finite_center_pow_eq_one n hn).subset ?_
    rintro x ⟨h1, h2⟩ i -
    refine ⟨Subgroup.mem_center_iff.2 fun y => ?_, congrFun h2 i⟩
    classical
    have h3 := congrFun (Subgroup.mem_center_iff.1 h1 (Pi.mulSingle i y)) i
    rwa [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same] at h3
  exists_cover Γ E _ _ _ S := by
    classical
    have hS := hasCentralizingLifts_of_finite
      (eq_top_of_finiteIndex_pi fun i => (hκ i).eq_top_of_finiteIndex) S
    choose φ hφ ℓ hℓ _ using fun i =>
      (hκ i).exists_lift (S.centralizerExtension hS) (MonoidHom.mulSingle K i)
    have h : ∀ i, (MonoidHom.mulSingle K i).comp (φ i) =
        (MonoidHom.piMap φ).comp (MonoidHom.mulSingle K i) := fun i =>
      MonoidHom.ext fun x => funext fun j =>
        (Pi.apply_mulSingle (fun j => φ j) (fun j => map_one (φ j)) i x j).symm
    obtain ⟨ℓ₁, h1, h2⟩ := exists_lift_of_centralizerExtension hS (q := MonoidHom.piMap φ)
      (exists_lift_pi (range_inl_centralizerExtension_le_center hS)
        (fun i => (hκ i).monoidHom_eq_one) fun i => ⟨ℓ i, (hℓ i).trans (h i)⟩)
    exact ⟨ℓ₁, h2, h1 ▸ IsDefinableQuotient.piMap hφ⟩

end Product

/-! ### Extensions of quotients of admissible groups -/

section Quotient

variable {K G : Type*} [Group K] [Group G] {α β : Type} [Finite β] {κ : K → β → M}
  {q : K →* G} {r : M → M → Prop}

/-- In an admissible group, all finite normal subgroups are definable. We assume that `M` has a
definable linear order. -/
theorem isDefinableSetOver_of_finite (hκ : IsAdmissible L A κ) (hr : IsDefinableOrder L A r)
    (N : Subgroup K) [N.Normal] [Finite N] : L.IsDefinableSetOver A (κ '' (N : Set K)) := by
  obtain ⟨s, hs⟩ := hr.exists_tuple β
  have hN : Nat.card N ≠ 0 := Nat.card_pos.ne'
  refine hs.isDefinableSetOver_of_subset ((hκ.finite_center_pow_eq_one _ hN).image κ)
    (hκ.isDefinableGroup.isDefinableSetOver_center_pow_eq_one _) (image_mono fun z hz => ⟨?_, ?_⟩)
  · exact le_center_of_finite hκ.eq_top_of_finiteIndex N hz
  · exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : N)))

/-- Let `K` be an admissible group, and let `q : K → G` be a surjective homomorphism with a finite
kernel. Then `G` has coordinates such that `G` and `q` are definable. We assume that `M` has a
definable linear order. -/
theorem exists_isDefinableQuotient_of_isDefinableOrder (hκ : IsAdmissible L A κ)
    (hr : IsDefinableOrder L A r) (hq : Function.Surjective q) (hN : Finite q.ker) :
    ∃ ι : G → β → M, IsDefinableQuotient L A q κ ι :=
  hκ.isDefinableGroup.exists_isDefinableQuotient hr hq hN (hκ.isDefinableSetOver_of_finite hr _)

variable [Finite α] {ι : G → α → M} {Γ E : Type*} [Group Γ] [Finite Γ] [Group E]

/-- Let `G` be a definable quotient of an admissible group by a finite subgroup. Every extension of
`G` by a finite group is given by a definable cocycle. We assume that `M` has a definable linear
order. -/
theorem hasDefinableCocycle_of_isDefinableOrder (hκ : IsAdmissible L A κ)
    (hr : IsDefinableOrder L A r) (hq : IsDefinableQuotient L A q κ ι)
    (S : GroupExtension Γ E G) : HasDefinableCocycle L A S ι :=
  let ⟨_, hφ, _, hℓ, hℓΓ⟩ := hκ.exists_lift S q
  (hq.comp hφ).hasDefinableCocycle hr hℓ hℓΓ

/-- Let `G` be a definable quotient of an admissible group by a finite subgroup. Every extension of
`G` by a finite group `Γ` is equivalent to a definable extension. We assume that `M` has a definable
linear order and `|Γ|` definable elements. -/
theorem hasDefinableModel_of_isDefinableOrder (hκ : IsAdmissible L A κ)
    (hr : IsDefinableOrder L A r) (hq : IsDefinableQuotient L A q κ ι)
    (hM : ∃ t : Γ → M, Function.Injective t ∧ ∀ γ, A.Definable₁ L {t γ})
    (S : GroupExtension Γ E G) : HasDefinableModel L A S ι :=
  let ⟨_, hφ, _, hℓ, hℓΓ⟩ := hκ.exists_lift S q
  (hq.comp hφ).hasDefinableModel hr hℓ hℓΓ hM

end Quotient

/-! ### Real closed fields -/

section Field

variable {F : Type*} [Field F] [IsRealClosed F] [L.Structure F] [DefinableField L F] {A : Set F}
  {K G : Type*} [Group K] [Group G] {α β : Type} [Finite β] {κ : K → β → F} {q : K →* G}

/-- Let `F` be a real closed field, possibly with additional structure. Let `G` be a definable
quotient of an admissible group by a finite subgroup. Every extension of `G` by a finite group is
given by a definable cocycle. -/
theorem hasDefinableCocycle [Finite α] {ι : G → α → F} (hκ : IsAdmissible L A κ)
    (hq : IsDefinableQuotient L A q κ ι) {Γ E : Type*} [Group Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) : HasDefinableCocycle L A S ι :=
  hκ.hasDefinableCocycle_of_isDefinableOrder
    (isDefinableOrder_isSquare_sub IsRealClosed.isSquare_or_isSquare_neg) hq S

/-- Let `F` be a real closed field, possibly with additional structure. Let `G` be a definable
quotient of an admissible group by a finite subgroup. Every extension of `G` by a finite group is
equivalent to a definable extension. -/
theorem hasDefinableModel [Finite α] {ι : G → α → F} (hκ : IsAdmissible L A κ)
    (hq : IsDefinableQuotient L A q κ ι) {Γ E : Type*} [Group Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) : HasDefinableModel L A S ι := by
  obtain ⟨t, ht, ht'⟩ := exists_injective_definable (L := L) (F := F) Γ
  exact hκ.hasDefinableModel_of_isDefinableOrder
    (isDefinableOrder_isSquare_sub IsRealClosed.isSquare_or_isSquare_neg) hq
    ⟨t, ht, fun γ => (ht' γ).mono (empty_subset A)⟩ S

/-- **Extensions of quotients of admissible groups.** Let `F` be a real closed field, possibly with
additional structure. Let `K` be a group that is admissible over `A ⊆ F`, and let `q : K → G` be a
surjective homomorphism with a finite kernel. Then we can give the elements of `G` by tuples from
`F` such that

* the group `G` and the homomorphism `q` are definable with parameters from `A`;
* every extension of `G` by a finite group is equivalent to an extension that is definable with
  parameters from `A`, and it is given by a cocycle that is definable with parameters from `A`.

If the elements of `G` are already given by tuples from `F` in such a way that `q` is definable,
then the second statement holds for these tuples (`P0109.IsAdmissible.hasDefinableModel` and
`P0109.IsAdmissible.hasDefinableCocycle`). -/
theorem exists_isDefinableQuotient (hκ : IsAdmissible L A κ) (hq : Function.Surjective q)
    (hN : Finite q.ker) : ∃ ι : G → β → F, IsDefinableQuotient L A q κ ι ∧
      ∀ (Γ E : Type*) [Group Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E G),
        HasDefinableModel L A S ι ∧ HasDefinableCocycle L A S ι :=
  let ⟨ι, hι⟩ := hκ.exists_isDefinableQuotient_of_isDefinableOrder
    (isDefinableOrder_isSquare_sub IsRealClosed.isSquare_or_isSquare_neg) hq hN
  ⟨ι, hι, fun _ _ _ _ _ S => ⟨hκ.hasDefinableModel hι S, hκ.hasDefinableCocycle hι S⟩⟩

end Field

end IsAdmissible

end P0109
