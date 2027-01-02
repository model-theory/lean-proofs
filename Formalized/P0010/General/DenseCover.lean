module

public import Formalized.P0010.General.MaxBox
public import Formalized.P0109.General.Linear.AutGroup
public import Formalized.P0109.General.Structure
import Formalized.P0010.General.Cover
import Formalized.P0010.General.Curve
import Formalized.P0010.General.NotCoherent
import Formalized.P0109.General.Field.IntervalLemmas
import Formalized.P0109.General.Field.OfGroup

/-!
# A definable field that covers the strongly minimal structure, for dense orders

Let `U` be an o-minimal expansion of a dense linear order without endpoints, and let `M` be a
strongly minimal structure that is a reduct of a structure interpreted in `U`. Suppose that there is
a definable family of plane curves in `M` such that there is a curve through almost any two points
(`P0021.PlaneFamily`); such a family exists if `M` is not locally modular. We show that there are a
definable ordered field whose universe is a convex subset of `U`, and finitely many definable maps
from powers of this field to `M` whose images cover `M` (`P0010.exists_defField_cover`). The
universe of the field can be chosen such that it does not contain a given finite number of elements.
This is Proposition A.1 of the paper for dense orders.

The proof in the paper quotes the trichotomy theorem of Y. Peterzil and S. Starchenko, *A trichotomy
theorem for o-minimal structures*, Proc. London Math. Soc. (3) 77 (1998), 481–523. Here we use
directly that a definable family of functions that is nowhere coherent gives a definable field
(`Formalized.P0109.General.Field`), and that the curves in `M` give such a family
(`P0010.MaxBox.exists_isNowhereCoherent`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.General

universe u v u' v' w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [DenselyOrdered U] [NoMinOrder U]
  [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.Structure U] [L.OrderedStructure U] [L.IsOMinimal U]
  {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace L U M] [IsSort L U M]

/-- **A field that covers the strongly minimal structure.** If there is a family of plane curves in
`M` with a curve through almost any two points, then there are a definable ordered field on a convex
subset of `U` and finitely many definable maps from powers of this subset to `M` such that the
images cover `M`. The subset can be chosen such that it contains no element of a given finite
set `P`. -/
theorem exists_defField_cover [Infinite M] (hred : IsReduct L U L' M)
    (T : P0021.PlaneFamily L' M) {P : Set U} (hP : P.Finite) :
    ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L U E),
      IsStrictOrderedRing E ∧ (∀ x, C.code x ∉ P) ∧ ∃ (K m : ℕ) (c : Fin K → (Fin m → U) → M),
        (∀ k, L.DefinableOver (univ : Set U) (c k)) ∧
          ∀ v, ∃ k x, (∀ i, x i ∈ range C.code) ∧ c k x = v := by
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  have hT := hred.definable_planeFamily T
  obtain ⟨e₀, p₀, q₀, he₀, hpq₀, hinj₀⟩ := exists_Ioo_injOn_of_infinite_sort L U M
  obtain ⟨S₀⟩ := nonempty_maxBox he₀ hpq₀ (subset_univ _) hinj₀
  obtain ⟨e, p, q, n, Φ, a, b, he, hpq, hinj, hΦ, hab, hnc⟩ := S₀.exists_isNowhereCoherent hT
  obtain ⟨X, Y, A, F, hX, hF⟩ := exists_isNiceFamily_of_not_isCoherent hΦ hab hpq hnc
  -- a smaller interval of slopes that contains no element of `P`
  have hPd : L.IsDefinableSetOver (univ : Set U) P :=
    .of_finite hP fun _ _ => .eq .id (.const_sort _)
  obtain ⟨p₂, q₂, hpq₂, hsub₂⟩ : ∃ p₂ q₂, p₂ < q₂ ∧ Ioo p₂ q₂ ⊆ A \ P := by
    obtain ⟨p₂, q₂, hpq₂, rfl⟩ := hF.isInterval_slopes
    exact exists_Ioo_subset_of_infinite (L := L) (.and (.and (.lt (.const_sort p₂) .id)
      (.lt .id (.const_sort q₂))) (.not hPd)) ((Ioo_infinite hpq₂).sdiff hP)
  have hF' := hF.mono hF.isInterval_source subset_rfl hF.isInterval_target subset_rfl
    ⟨p₂, q₂, hpq₂, rfl⟩ fun x hx => (hsub₂ hx).1
  obtain ⟨E, _, _, C, e₁, hE, hCA, he₁, hmono, hmaps⟩ := hF'.exists_defField
  -- the universe of the field is mapped to `M` by an injective map
  have hCd : L.IsDefinableSetOver (univ : Set U) (range C.code) := by
    let _ := C.plotSpace
    have h : L.IsDefinableSetOver (univ : Set U) (univ : Set E) := .const_prop True
    rw [← image_univ]
    exact C.isDefinableSetOver_iff.1 h
  have hCinf : (range C.code).Infinite := infinite_range_of_injective C.strictMono.injective
  obtain ⟨p₁, q₁, hpq₁, hsub⟩ := exists_Ioo_subset_of_infinite hCd hCinf
  have hinj₁ : InjOn (fun t => e (e₁ t)) (Ioo p₁ q₁) := by
    intro s hs t ht hst
    exact hmono.injOn (hsub hs) (hsub ht) (hinj (hX (hmaps (hsub hs))) (hX (hmaps (hsub ht))) hst)
  obtain ⟨S⟩ := nonempty_maxBox (he.comp he₁) hpq₁ hsub hinj₁
  exact ⟨E, _, _, C, hE, fun x => (hsub₂ (hCA ⟨x, rfl⟩)).2, S.exists_cover hT⟩

end P0010
