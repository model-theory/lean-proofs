module

public import Formalized.Common.Imaginary
public import Formalized.Common.NSOP1.Basic
import Formalized.Vendor.PaperLib.GroupTheory.NeumannSeparation

/-!
# The algebraic closure of imaginary elements in a monster model

Let `𝕄` be a monster model. The automorphisms of `𝕄` act on the imaginary elements.

* `FirstOrder.Language.Imaginary.map`: this action.
* `FirstOrder.Language.exists_definable_subset`: if the definable set `Y` contains all conjugates
  of the tuple `a` over the small set `A`, then it contains a neighbourhood of `a` that is definable
  over `A`.
* `FirstOrder.Language.mem_aclEq_iff`: an imaginary element belongs to the algebraic closure of a
  small set `A` if and only if it has only finitely many conjugates over `A`.
* `FirstOrder.Language.Imaginary.map_mem_aclEq_iff`: an automorphism `σ` maps the algebraic closure
  of `A` to that of `σ(A)`.
-/

@[expose] public section

universe u v w u₁

open Set Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Imaginary

variable {M : Type w} [L.Structure M]

/-- The imaginary element that is given by a tuple. -/
def of (S : ImaginarySort L M) (x : Fin S.arity → M) : Imaginary L M := ⟨S, Quotient.mk _ x⟩

theorem of_eq_of {S : ImaginarySort L M} {x y : Fin S.arity → M} :
    of S x = of S y ↔ S.rel x y := by
  refine ⟨fun h => Quotient.exact (s := S.rel) ?_, fun h => ?_⟩
  · simpa [of] using h
  · exact congrArg (Imaginary.mk S) (Quotient.sound (s := S.rel) h)

/-- A representative of the class. -/
noncomputable def rep (e : Imaginary L M) : Fin e.sort.arity → M := e.cls.out

theorem of_rep (e : Imaginary L M) : of e.sort e.rep = e :=
  congrArg (Imaginary.mk e.sort) (Quotient.out_eq e.cls)

theorem _root_.FirstOrder.Language.ImaginarySort.rel_comp_iff (S : ImaginarySort L M)
    (σ : M ≃[L] M) {x y : Fin S.arity → M} : S.rel (σ ∘ x) (σ ∘ y) ↔ S.rel x y := by
  have := S.definable.equiv_comp_mem_iff σ (by simp) (Sum.elim x y)
  rwa [mem_ofPred_eq, mem_ofPred_eq, Sum.comp_elim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at this

/-- The class of a tuple `c` is definable over the entries of `c`. -/
theorem _root_.FirstOrder.Language.ImaginarySort.definable_rel_left (S : ImaginarySort L M)
    (c : Fin S.arity → M) : (range c).Definable L {x | S.rel c x} := by
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 S.definable
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.map (fun i => ⟨c i, i, rfl⟩) id), ?_⟩
  ext x
  have := Set.ext_iff.1 hφ (Sum.elim c x)
  simp only [mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
  exact this

/-- The image of an imaginary element under an automorphism. -/
def map (σ : M ≃[L] M) (e : Imaginary L M) : Imaginary L M :=
  ⟨e.sort, Quotient.map' (σ ∘ ·) (fun _ _ h => (e.sort.rel_comp_iff σ).2 h) e.cls⟩

theorem map_of (σ : M ≃[L] M) (S : ImaginarySort L M) (x : Fin S.arity → M) :
    (of S x).map σ = of S (σ ∘ x) := rfl

theorem map_map (σ τ : M ≃[L] M) (e : Imaginary L M) : (e.map σ).map τ = e.map (τ.comp σ) := by
  rw [← e.of_rep]
  rfl

theorem map_refl (e : Imaginary L M) : e.map (Equiv.refl L M) = e := by
  rw [← e.of_rep]
  rfl

theorem mem_aclEq_iff_exists {A : Set M} {e : Imaginary L M} :
    e ∈ L.aclEq A ↔ ∃ X : Set (Fin e.sort.arity → M), A.Definable L X ∧
      (of e.sort '' X).Finite ∧ e ∈ of e.sort '' X := by
  have h : Function.Injective (Imaginary.mk (L := L) e.sort) := fun a b h => by simpa using h
  refine exists_congr fun X => and_congr Iff.rfl ?_
  rw [show of e.sort = Imaginary.mk e.sort ∘ Quotient.mk e.sort.rel from rfl, image_comp,
    finite_image_iff h.injOn]
  exact and_congr Iff.rfl (h.mem_set_image (a := e.cls)).symm

end Imaginary

variable {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄] [BigMonster L κ 𝕄]
  [RegularUncountable κ] {A B : Set 𝕄}

/-- If the definable set `Y` contains all conjugates of the tuple `a` over the small set `A`, then
there is a subset of `Y` that is definable over `A` and contains `a`. -/
theorem exists_definable_subset [SmallerThan κ A] [SmallerThan κ B] {ι : Type u₁}
    [SmallerThan κ ι] {a : ι → 𝕄} {Y : Set (ι → 𝕄)} (hY : B.Definable L Y)
    (h : ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A → σ ∘ a ∈ Y) :
    ∃ X : Set (ι → 𝕄), A.Definable L X ∧ a ∈ X ∧ X ⊆ Y := by
  have hκ : ℵ₀ < κ := RegularUncountable.aleph0_lt
  by_contra! H
  have hfin (s : Finset (Option {X : Set (ι → 𝕄) // A.Definable L X ∧ a ∈ X})) :
      (⋂ i ∈ s, (i.elim Yᶜ Subtype.val : Set (ι → 𝕄))).Nonempty := by
    classical
    let X : Set (ι → 𝕄) := ⋂₀ (Subtype.val ''
      ({X | some X ∈ s} : Set {X // A.Definable L X ∧ a ∈ X}))
    have hX : A.Definable L X := by
      refine Definable.sInter_of_finite (Finite.image _ ?_) ?_
      · exact (s.finite_toSet.preimage (Option.some_injective _).injOn)
      · rintro _ ⟨X, -, rfl⟩
        exact X.2.1
    have ha : a ∈ X := by
      rintro _ ⟨X, -, rfl⟩
      exact X.2.2
    obtain ⟨y, hy, hyY⟩ := not_subset.1 (H X hX ha)
    refine ⟨y, mem_iInter₂.2 fun i hi => ?_⟩
    cases i with
    | none => exact hyY
    | some Z => exact hy _ ⟨Z, hi, rfl⟩
  obtain ⟨y, hy⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).iInter_nonempty hκ.le
    (SmallerThan.mk_lt κ ↥(A ∪ B)) (SmallerThan.lift_mk_lt κ ι) (fun i => by
      cases i with
      | none => exact (hY.mono subset_union_right).compl
      | some X => exact X.2.1.mono subset_union_left) hfin
  rw [mem_iInter] at hy
  have : L.ConjOver A a y := conjOver_iff_sameTypeOver.2 <| by
    refine sameTypeOver_iff_forall_definable.2 fun X hX => ⟨fun ha => hy (some ⟨X, hX, ha⟩), ?_⟩
    intro hyX
    by_contra ha
    exact hy (some ⟨Xᶜ, hX.compl, ha⟩) hyX
  obtain ⟨σ, hσ, rfl⟩ := this
  exact hy none (h σ hσ)

/-- If an imaginary element has only finitely many conjugates over the small set `A`, then it
belongs to a set of its conjugates over `A` that is definable over `A`. -/
theorem exists_definable_of_finite [SmallerThan κ A] {e : Imaginary L 𝕄}
    (h : {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ e.map σ = e'}.Finite) :
    ∃ X : Set (Fin e.sort.arity → 𝕄), A.Definable L X ∧ e.rep ∈ X ∧
      ∀ x ∈ X, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ e.map σ = Imaginary.of e.sort x := by
  obtain ⟨t, ht, hbij⟩ := exists_subset_bijOn {σ : 𝕄 ≃[L] 𝕄 | σ.Fixes A} fun σ => e.map σ
  have htfin : t.Finite := hbij.finite_iff_finite.2 h
  -- the tuples that represent one of the conjugates
  let B : Set 𝕄 := ⋃ σ : t, range (σ.1 ∘ e.rep)
  have := htfin.to_subtype
  have : SmallerThan κ B := inferInstance
  have hY (σ : 𝕄 ≃[L] 𝕄) (hσ : σ.Fixes A) :
      σ ∘ e.rep ∈ ⋃ σ : t, {y | e.sort.rel (σ.1 ∘ e.rep) y} := by
    obtain ⟨τ, hτ, h'⟩ := hbij.surjOn ⟨σ, hσ, rfl⟩
    have h'' : e.map τ = e.map σ := h'
    rw [← e.of_rep] at h''
    exact mem_iUnion.2 ⟨⟨τ, hτ⟩, Imaginary.of_eq_of.1 h''⟩
  obtain ⟨X, hX, hx, hXY⟩ := exists_definable_subset (κ := κ) (A := A) (B := B)
    (definable_iUnion_of_finite fun σ => (e.sort.definable_rel_left _).mono
      (subset_iUnion (fun σ : t => range (σ.1 ∘ e.rep)) σ)) hY
  refine ⟨X, hX, hx, fun y hy => ?_⟩
  obtain ⟨σ, hσ⟩ := mem_iUnion.1 (hXY hy)
  refine ⟨σ.1, ht σ.2, ?_⟩
  conv_lhs => rw [← e.of_rep]
  exact Imaginary.of_eq_of.2 hσ

/-- An imaginary element belongs to the algebraic closure of the small set `A` if and only if it
has only finitely many conjugates over `A`. -/
theorem mem_aclEq_iff [SmallerThan κ A] {e : Imaginary L 𝕄} :
    e ∈ L.aclEq A ↔ {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ e.map σ = e'}.Finite := by
  constructor
  · intro h
    obtain ⟨X, hX, hfin, x, hx, hxe⟩ := Imaginary.mem_aclEq_iff_exists.1 h
    refine hfin.subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨σ ∘ x, (hX.equiv_comp_mem_iff σ hσ x).2 hx, ?_⟩
    conv_rhs => rw [← hxe]
    rfl
  · intro h
    obtain ⟨X, hX, hx, hX'⟩ := exists_definable_of_finite h
    refine Imaginary.mem_aclEq_iff_exists.2 ⟨X, hX, h.subset ?_, e.rep, hx, e.of_rep⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hX' y hy

/-- An automorphism `σ` maps the algebraic closure of `A` to that of `σ(A)`. -/
theorem Imaginary.map_mem_aclEq [SmallerThan κ A] {e : Imaginary L 𝕄} (h : e ∈ L.aclEq A)
    (σ : 𝕄 ≃[L] 𝕄) : e.map σ ∈ L.aclEq (σ '' A) := by
  refine mem_aclEq_iff.2 (((mem_aclEq_iff.1 h).image (Imaginary.map σ)).subset ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨_, ⟨(σ.symm.comp τ).comp σ, ?_, rfl⟩, ?_⟩
  · have := hτ.conj σ.symm
    rwa [Equiv.symm_image_image] at this
  · rw [Imaginary.map_map, Imaginary.map_map]
    congr 1
    ext x
    simp

theorem Imaginary.map_mem_aclEq_iff [SmallerThan κ A] {e : Imaginary L 𝕄} {σ : 𝕄 ≃[L] 𝕄} :
    e.map σ ∈ L.aclEq (σ '' A) ↔ e ∈ L.aclEq A := by
  refine ⟨fun h => ?_, fun h => Imaginary.map_mem_aclEq h σ⟩
  have := Imaginary.map_mem_aclEq h σ.symm
  rw [Equiv.symm_image_image, Imaginary.map_map] at this
  convert this
  conv_lhs => rw [← e.map_refl]
  congr 1
  ext x
  simp

end FirstOrder.Language
