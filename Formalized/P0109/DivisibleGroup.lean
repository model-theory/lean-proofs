module

public import Formalized.P0109.Admissible
public import Formalized.P0109.UnitQuaternions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.GroupExtension.Pullback

/-!
# Extensions of divisible commutative groups, and the circle group

A commutative group `T` is *divisible* if for every `n ≥ 1` every element of `T` has an `n`-th root.
In this file we study extensions `1 → Γ → E → T → 1` by a finite group `Γ`. Such an extension need
not split. For example, the homomorphism `z ↦ z²` from the circle group onto itself is an extension
by a group with two elements that does not split. We show that every extension splits after a
multiplication: for some `m ≥ 1` there is a homomorphism `ℓ : T → E` over the homomorphism `t ↦ tᵐ`
whose values commute with the elements of `Γ`. It follows that the extension is definable, if `T` is
definable and has only finitely many elements `t` with `tⁿ = 1`, for every `n ≥ 1`.

## The proof

Suppose first that `Γ` lies in the centre of `E`, and let `m` be the order of `Γ`. For a fixed
element `f` of `E`, the commutators of `f` with the elements of `E` define a homomorphism from `T`
to `Γ`. It is trivial, because `T` is divisible and `Γ` is finite. So `E` is commutative, and
`e ↦ eᵐ` is a homomorphism from `E` to `E`. It is trivial on `Γ`, and therefore it defines a
homomorphism from `T` to `E`. In the general case, we replace `E` by the centralizer of `Γ`. It is
an extension of `T` by the centre of `Γ`, because `T` has no proper subgroup of finite index.

This is the proof of Lemma 2.7 in version 1 of the paper. The result for commutative groups that are
definable in o-minimal structures is due to Berarducci, Peterzil and Pillay (*Group covers,
o-minimality, and categoricity*, Confluentes Math. 2 (2010), 473–496, Theorem 2.9).

## Main results

* `GroupExtension.exists_lift_comp_powMonoidHom`: let `T` be a divisible commutative group, and let
  `q : T → G` be a homomorphism. For every extension of `G` by a finite group there is an integer
  `m ≥ 1` such that `t ↦ q(tᵐ)` has a lift to the extension.
* `GroupExtension.exists_lift_comp_powMonoidHom_prodMap`: the same for `T × K` and the homomorphism
  `(t,x) ↦ q(tᵐ,x)`, if all extensions of the group `K` by finite groups are trivial.
* `P0109.IsDefinableGroup.isAdmissible_of_divisible`: a definable divisible commutative group `T` is
  admissible, if for every `n ≥ 1` it has only finitely many elements `t` with `tⁿ = 1`. By the
  results of the file `Formalized.P0109.Admissible`, the extensions of `T` and of its quotients by
  finite subgroups are definable. The same is true for products of `T` with other admissible groups.
  The special case of the extensions of `T` itself is
  `P0109.IsDefinableGroup.hasDefinableModel_of_divisible`.
* `P0109.isAdmissible_circleGroup`: the circle group over a real closed field `F` is admissible. Its
  elements are given by two coordinates in `F`, and no parameters are needed.
* `P0109.hasDefinableModel_torus`: every extension of a finite power of the circle group by a finite
  group is equivalent to an extension that is definable without parameters.

A commutative definably connected group in an o-minimal structure is divisible, and it has only
finitely many elements `t` with `tⁿ = 1` (Lemma 2.3 of the paper; this goes back to Strzebonski). So
the third result can be applied to all these groups. The two properties are proved in the file
`Formalized.P0109.General.Groups` (`P0109.General.exists_pow_eq`,
`P0109.General.finite_setOf_pow_eq_one`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v

/-! ### Lifts to an extension -/

namespace GroupExtension

section Central

variable {Γ E T : Type*} [Group Γ] [Group E] [CommGroup T] {S : GroupExtension Γ E T} {m : ℕ}

/-- Let `m` be an integer such that `γᵐ = 1` for all elements `γ` of `Γ`, and let `T` be a
commutative group in which every element has an `m`-th root. In a central extension of `T` by `Γ`,
the middle group is commutative. -/
theorem commute_of_exists_pow_eq (hS : S.inl.range ≤ Subgroup.center E) (hΓ : ∀ γ : Γ, γ ^ m = 1)
    (hT : ∀ t : T, ∃ u, u ^ m = t) (e f : E) : Commute e f :=
  commute_of_forall_monoidHom_eq_one hS (MonoidHom.eq_one_of_forall_exists_pow_eq hT hΓ)
    (MonoidHom.id T) rfl fun _ => Commute.all _ _

/-- Let `m` be an integer such that `γᵐ = 1` for all elements `γ` of `Γ`, and let `T` be a
commutative group in which every element has an `m`-th root. For every central extension of `T` by
`Γ`, the homomorphism `t ↦ tᵐ` has a lift to the extension. The reason is that the homomorphism
`e ↦ eᵐ` of the middle group is trivial on the kernel `Γ`. -/
theorem exists_lift_powMonoidHom (hS : S.inl.range ≤ Subgroup.center E) (hΓ : ∀ γ : Γ, γ ^ m = 1)
    (hT : ∀ t : T, ∃ u, u ^ m = t) : ∃ ℓ : T →* E, S.rightHom.comp ℓ = powMonoidHom m := by
  let p : E →* E :=
    { toFun := fun e => e ^ m
      map_one' := one_pow m
      map_mul' := fun e f => (commute_of_exists_pow_eq hS hΓ hT e f).mul_pow m }
  have hp : S.rightHom.ker ≤ p.ker := by
    rw [← S.range_inl_eq_ker_rightHom]
    rintro _ ⟨γ, rfl⟩
    change S.inl γ ^ m = 1
    rw [← map_pow, hΓ, map_one]
  refine ⟨S.rightHom.liftOfSurjective S.rightHom_surjective ⟨p, hp⟩, MonoidHom.ext fun t => ?_⟩
  obtain ⟨e, rfl⟩ := S.rightHom_surjective t
  rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]
  exact map_pow S.rightHom e m

end Central

variable {Γ E G T K : Type*} [Group Γ] [Finite Γ] [Group E] [Group G] [CommGroup T] [Group K]

/-- **Extensions of quotients of divisible commutative groups.** Let `T` be a divisible commutative
group, and let `q : T → G` be a homomorphism. For every extension of `G` by a finite group `Γ` there
is an integer `m ≥ 1` such that the homomorphism `t ↦ q(tᵐ)` has a lift to the extension, and such
that the values of the lift commute with the elements of `Γ`. We can take the order of the centre of
`Γ` for `m`. -/
theorem exists_lift_comp_powMonoidHom (hT : ∀ n ≠ 0, ∀ t : T, ∃ u, u ^ n = t)
    (S : GroupExtension Γ E G) (q : T →* G) :
    ∃ m ≠ 0, ∃ ℓ : T →* E, S.rightHom.comp ℓ = q.comp (powMonoidHom m) ∧
      ∀ t γ, Commute (ℓ t) (S.inl γ) := by
  have hS := hasCentralizingLifts_of_finite (Subgroup.eq_top_of_forall_exists_pow_eq hT)
    (S.pullback q)
  have hm : Nat.card (Subgroup.center Γ) ≠ 0 := Nat.card_pos.ne'
  exact ⟨_, hm, exists_lift_of_pullback (exists_lift_of_centralizerExtension hS
    (exists_lift_powMonoidHom (range_inl_centralizerExtension_le_center hS)
      (fun _ => pow_card_eq_one') (hT _ hm)))⟩

/-- **Extensions of quotients of `T × K`.** Let `T` be a divisible commutative group, let `K` be a
group whose extensions by finite groups are trivial, and let `q : T × K → G` be a homomorphism. For
every extension of `G` by a finite group `Γ` there is an integer `m ≥ 1` such that the homomorphism
`(t,x) ↦ q(tᵐ,x)` has a lift to the extension, and such that the values of the lift commute with the
elements of `Γ`. -/
theorem exists_lift_comp_powMonoidHom_prodMap (hT : ∀ n ≠ 0, ∀ t : T, ∃ u, u ^ n = t)
    (hK : P0109.HasTrivialFiniteExtensions K) (S : GroupExtension Γ E G) (q : T × K →* G) :
    ∃ m ≠ 0, ∃ ℓ : T × K →* E,
      S.rightHom.comp ℓ = q.comp ((powMonoidHom m).prodMap (MonoidHom.id K)) ∧
        ∀ x γ, Commute (ℓ x) (S.inl γ) := by
  have h1 : ∀ H : Subgroup T, H.Normal → H.FiniteIndex → H = ⊤ :=
    Subgroup.eq_top_of_forall_exists_pow_eq hT
  have hS := hasCentralizingLifts_of_finite
    (P0109.eq_top_of_finiteIndex_prod h1 hK.eq_top_of_finiteIndex) (S.pullback q)
  obtain ⟨m, hm, ℓ, hℓ, -⟩ := exists_lift_comp_powMonoidHom hT
    ((S.pullback q).centralizerExtension hS) (MonoidHom.inl T K)
  refine ⟨m, hm, exists_lift_of_pullback (exists_lift_of_centralizerExtension hS
    (exists_lift_prod (range_inl_centralizerExtension_le_center hS) (fun χ => ?_)
      ⟨ℓ, hℓ.trans (MonoidHom.ext fun _ => rfl)⟩ ?_))⟩
  · rw [← MonoidHom.ker_eq_top_iff]
    exact h1 _ inferInstance inferInstance
  · obtain ⟨ℓ', hℓ', -⟩ := hK.exists_lift ((S.pullback q).centralizerExtension hS)
      (MonoidHom.inr T K)
    exact ⟨ℓ', hℓ'.trans (MonoidHom.ext fun x => Prod.ext (one_pow m).symm rfl)⟩

end GroupExtension

namespace P0109

/-! ### Definable divisible groups -/

section Definable

variable {L : Language.{u, v}} {M : Type*} [L.Structure M] {A : Set M} {T : Type*} [CommGroup T]
  {β : Type} [Finite β] {κ : T → β → M}

/-- Let `T` be a definable commutative group. Suppose that for every `n ≥ 1` every element of `T`
has an `n`-th root and that there are only finitely many elements `t` with `tⁿ = 1`. Then `T` is
admissible. -/
theorem IsDefinableGroup.isAdmissible_of_divisible (hκ : IsDefinableGroup L A κ)
    (hT : ∀ n ≠ 0, ∀ t : T, ∃ u, u ^ n = t) (hT' : ∀ n : ℕ, n ≠ 0 → {t : T | t ^ n = 1}.Finite) :
    IsAdmissible L A κ where
  isDefinableGroup := hκ
  finite_center_pow_eq_one n hn := (hT' n hn).subset fun _ hz => hz.2
  exists_cover Γ E _ _ _ S := by
    obtain ⟨m, hm, ℓ, hℓ, hℓΓ⟩ :=
      GroupExtension.exists_lift_comp_powMonoidHom hT S (MonoidHom.id T)
    refine ⟨ℓ, hℓΓ, ?_⟩
    rw [hℓ, MonoidHom.id_comp]
    exact ⟨hκ, hT m hm, (hT' m hm).to_subtype, hκ.injective, hκ.isDefinableSetOver_pow m⟩

/-- **Extensions of definable divisible commutative groups.** Let `M` be a structure with a
definable linear order, for example an ordered structure (`P0109.isDefinableOrder_lt`). Let `T` be a
definable commutative group such that for every `n ≥ 1` every element of `T` has an `n`-th root and
there are only finitely many elements `t` with `tⁿ = 1`. Then every extension of `T` by a finite
group `Γ` is equivalent to a definable extension. We assume that `M` has `|Γ|` definable elements.
If all elements of `M` may be used as parameters, then this means that `M` has at least `|Γ|`
elements. -/
theorem IsDefinableGroup.hasDefinableModel_of_divisible (hκ : IsDefinableGroup L A κ)
    (hT : ∀ n ≠ 0, ∀ t : T, ∃ u, u ^ n = t) (hT' : ∀ n : ℕ, n ≠ 0 → {t : T | t ^ n = 1}.Finite)
    {r : M → M → Prop} (hr : IsDefinableOrder L A r) {Γ E : Type*} [Group Γ] [Finite Γ] [Group E]
    (hM : ∃ t : Γ → M, Function.Injective t ∧ ∀ γ, A.Definable₁ L {t γ})
    (S : GroupExtension Γ E T) : HasDefinableModel L A S κ :=
  (hκ.isAdmissible_of_divisible hT hT').hasDefinableModel_of_isDefinableOrder hr
    hκ.isDefinableQuotient_id hM S

end Definable

/-! ### The circle group -/

section Circle

variable {F : Type*} [Field F]

/-- The coordinates of an element `a + b i` of the circle group are `a` and `b`. -/
def circleEntries (z : CircleGroup F) : Fin 2 → F := ![z.1.re, z.1.im]

theorem circleEntries_injective : Function.Injective (circleEntries (F := F)) := fun _ _ h =>
  Subtype.ext (QuadraticAlgebra.ext (congrFun h 0) (congrFun h 1))

/-- The circle group is definable without parameters. -/
theorem isDefinableGroup_circleEntries {L : Language.{u, v}} [L.Structure F] [DefinableField L F] :
    IsDefinableGroup L (∅ : Set F) (circleEntries (F := F)) where
  injective := circleEntries_injective
  definable_mul := by
    have h : {p : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → F | ∃ x y : CircleGroup F,
          p = Sum.elim (Sum.elim (circleEntries x) (circleEntries y)) (circleEntries (x * y))} =
        {p | (p (.inl (.inl 0)) * p (.inl (.inl 0)) + p (.inl (.inl 1)) * p (.inl (.inl 1)) = 1 ∧
          p (.inl (.inr 0)) * p (.inl (.inr 0)) + p (.inl (.inr 1)) * p (.inl (.inr 1)) = 1) ∧
          p (.inr 0) = p (.inl (.inl 0)) * p (.inl (.inr 0)) -
            p (.inl (.inl 1)) * p (.inl (.inr 1)) ∧
          p (.inr 1) = p (.inl (.inl 0)) * p (.inl (.inr 1)) +
            p (.inl (.inl 1)) * p (.inl (.inr 0))} := by
      ext p
      simp only [mem_ofPred_eq, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        Fin.forall_fin_two]
      constructor
      · rintro ⟨x, y, ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
        have hx := sq_add_sq_eq_one x
        have hy := sq_add_sq_eq_one y
        rw [h1, h2, h3, h4, h5, h6]
        refine ⟨⟨(by linear_combination hx : x.1.re * x.1.re + x.1.im * x.1.im = 1),
          (by linear_combination hy : y.1.re * y.1.re + y.1.im * y.1.im = 1)⟩, ?_, ?_⟩
        · change (x.1 * y.1).re = x.1.re * y.1.re - x.1.im * y.1.im
          rw [QuadraticAlgebra.re_mul]
          ring
        · change (x.1 * y.1).im = x.1.re * y.1.im + x.1.im * y.1.re
          rw [QuadraticAlgebra.im_mul]
          ring
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨⟨_, _⟩, ?_⟩, ⟨⟨_, _⟩, ?_⟩, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, h3.trans ?_, h4.trans ?_⟩
        · rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, QuadraticAlgebra.norm_def]
          linear_combination h1
        · rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, QuadraticAlgebra.norm_def]
          linear_combination h2
        · refine Eq.trans ?_ (QuadraticAlgebra.re_mul _ _).symm
          ring
        · refine Eq.trans ?_ (QuadraticAlgebra.im_mul _ _).symm
          ring
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop

/-- For `n ≥ 1` there are only finitely many elements `z` in the circle group with `zⁿ = 1`. They
are zeros of the polynomial `Xⁿ - 1` in the field `F(i)`. -/
theorem finite_circleGroup_pow_eq_one [IsSemireal F] {n : ℕ} (hn : n ≠ 0) :
    {z : CircleGroup F | z ^ n = 1}.Finite := by
  have h1 : Fact (¬ IsSquare (-1 : F)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one F h.isSumSq⟩
  refine ((Polynomial.nthRootsFinset n (1 : QuadraticAlgebra F (-1) 0)).finite_toSet.preimage
    Subtype.val_injective.injOn).subset fun z hz => ?_
  exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (congrArg Subtype.val hz)

variable [IsRealClosed F] {L : Language.{u, v}} [L.Structure F] [DefinableField L F]

/-- Let `F` be a real closed field, possibly with additional structure. The circle group is
admissible. No parameters are needed. -/
theorem isAdmissible_circleGroup : IsAdmissible L (∅ : Set F) (circleEntries (F := F)) :=
  isDefinableGroup_circleEntries.isAdmissible_of_divisible (fun _ hn => exists_pow_eq hn)
    fun _ hn => finite_circleGroup_pow_eq_one hn

/-- **Tori.** Let `F` be a real closed field, possibly with additional structure. Let `T` be a
finite power of the circle group. Every extension of `T` by a finite group is equivalent to an
extension that is definable without parameters, and it is given by a cocycle that is definable
without parameters. The coordinates of an element of `T` are the coordinates of its components. -/
theorem hasDefinableModel_torus {I : Type} [Finite I] {Γ E : Type*} [Group Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E (I → CircleGroup F)) :
    HasDefinableModel L (∅ : Set F) S
        (fun z (p : Σ _ : I, Fin 2) => circleEntries (z p.1) p.2) ∧
      HasDefinableCocycle L (∅ : Set F) S
        (fun z (p : Σ _ : I, Fin 2) => circleEntries (z p.1) p.2) :=
  have h := IsAdmissible.pi fun _ : I => isAdmissible_circleGroup (F := F) (L := L)
  ⟨h.hasDefinableModel h.isDefinableGroup.isDefinableQuotient_id S,
    h.hasDefinableCocycle h.isDefinableGroup.isDefinableQuotient_id S⟩

end Circle

end P0109
