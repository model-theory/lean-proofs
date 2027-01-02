module

public import Formalized.P0010.Germ
public import Formalized.P0010.LabelField
public import Mathlib.GroupTheory.OrderOfElement
import Formalized.Common.EncardUnion
import Formalized.Common.Generic.Nhds
import Formalized.Common.Trichotomy.StronglyMinimal
import Formalized.P0010.EndomorphismAux

/-!
# Definable endomorphisms from multiplication by matrices

Let `V` be the strongly minimal group that is interpretable in `M` and contains an infinitesimal
neighbourhood of `0` in `K^d` by the homomorphism `γ` (`P0010.BigPair.GermGroup`). For an
infinitesimal element `ζ` let `mat ζ` be the invertible matrix with bounded entries that belongs to
`ζ`, such that multiplication by `mat ζ` is algebraic in `M` for the labels
(`P0010.BigPair.LabelField`).

* `GermGroup.exists_hom`: there are a number `N ≥ 1` and an endomorphism `φ` of `V` that is
  definable in `M` such that `φ (γ n) = γ (N * mat ζ * n)` for all infinitesimal `n`.
* `GermGroup.exists_family`: there are a definable family of endomorphisms of `V` and an element
  `v₀` of infinite order such that the images of `v₀` form an infinite set. By the theorem in
  `Formalized.Common.ZilberField` it follows that there is a definable multiplication on `V` that
  makes `V` a field.

## The proof

Let `ζ` be generic, let `x` be generic over `ζ`, and let `n` be generic over `ζ` and `x`. The label
of `x + mat ζ * n` is algebraic over the labels of `x`, `ζ` and `x + n`
(`LabelField.lab_add_mul_mem_acl`). The element `γ n` of `V` relates the class of `x` to the class
of `x + n`, and `γ (mat ζ * n)` relates it to the class of `x + mat ζ * n`. So the pair
`(γ n, γ (mat ζ * n))` belongs to a definable set `E ⊆ V × V` with finite fibres over the first
coordinate, and the same is true for all elements near `n` (`GermGroup.exists_correspondence`).
Divide `E` into finitely many minimal definable sets. One of them contains the pairs
`(γ n', γ (mat ζ * n'))` for all `n'` near some `n₁`. If `k` is infinitesimal, then the translate of
this set by the pair `(γ k, γ (mat ζ * k))` has an infinite intersection with the set itself. By a
general theorem (`P0010.exists_monoidHom_of_minimal`) there are a definable endomorphism `φ` and a
number `N ≥ 1` such that `φ (γ k)` is the `N`-th power of `γ (mat ζ * k)`.

For the second statement, let the parameters in the formula that defines `φ` vary
(`InterpGroup.exists_family_of_monoidHom`), and let `n₀` be infinitesimal and generic over all
parameters. If the images of `v₀ = γ n₀` formed a finite set, then `mat ζ * n₀` would be definable
over `n₀` and a small set over which `ζ` and `n₀` are generic and independent. This contradicts the
assumption that the product `mat ζ * n₀` depends on `ζ`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy
open ClosureOperator (mem_closure_trans)

universe u v u' v' w

namespace P0010

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

namespace BigPair

/-! ### Multiplication by the matrices -/

namespace LabelField

variable (G : BP.LabelField) {D : Set K} {ζ ξ : Fin d → K}

/-- The product `mat ζ * ξ` of the matrix that belongs to `ζ` and the vector `ξ`. -/
def mul (ζ ξ : Fin d → K) : Fin d → K := (Matrix.of (G.mat ζ)).mulVec ξ

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The product is additive in the vector. -/
theorem mul_add (ζ x y : Fin d → K) : G.mul ζ (x + y) = G.mul ζ x + G.mul ζ y :=
  Matrix.mulVec_add _ x y

variable {G}

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] in
/-- The product is infinitesimal. -/
theorem mul_mem_mon (hζ : ζ ∈ mon L G.D₀ (0 : Fin d → K)) (hξ : ξ ∈ mon L D (0 : Fin d → K)) :
    G.mul ζ ξ ∈ mon L D (0 : Fin d → K) :=
  mulVec_mem_mon hξ (C := 2) fun i j => by exact_mod_cast G.abs_mat_le ζ hζ i j

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  in
/-- The product is a definable function of the vector. -/
theorem definableOver_mul (hD : G.D₀ ⊆ L.dcl K D) (hζ : crd ζ ⊆ L.dcl K D) :
    L.DefinableOver D (G.mul ζ) :=
  DefinableOver.mulVec ((G.definable_mat.mono_dcl hD).comp (DefinableOver.const_point hζ))
    DefinableOver.id

omit [OrderTopology K] in
/-- The product of `ξ` and the matrix that belongs to `ζ` is generic over `ζ` if `ξ` is. -/
theorem isGen_mul (hζ : ζ ∈ mon L G.D₀ (0 : Fin d → K)) (hD : G.D₀ ⊆ L.dcl K D)
    (hζD : crd ζ ⊆ L.dcl K D) (h : IsGen L D ξ) : IsGen L D (G.mul ζ ξ) := by
  have hinj : Function.Injective (G.mul ζ) :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (G.isUnit_mat ζ hζ))
  -- the vector `ξ` is the only solution of an equation over the product
  refine h.of_crd_subset rfl (crd_subset_of_finite (S := {y | G.mul ζ y = G.mul ζ ξ}) ?_ ?_ rfl)
  · exact (((definableOver_mul hD hζD).mono subset_union_left).eq_tuple
      (DefinableOver.const_point (subset_union_right.trans ((L.dcl K).le_closure _))))
  · exact (finite_singleton ξ).subset fun y hy => hinj hy

omit [OrderTopology K] in
/-- The label of `x + mat ζ * n` is algebraic over the labels of `ζ`, `x` and `x + n`. -/
theorem lab_add_mul_mem_acl {x n : Fin d → K} (hζ : ζ ∈ mon L G.D₀ (0 : Fin d → K))
    (hx : x ∈ mon L G.D₀ (0 : Fin d → K)) (hn : n ∈ mon L G.D₀ (0 : Fin d → K))
    (h₁ : IsGen L G.D₀ (x, n)) (h₂ : IsGen L G.D₀ (ζ, n)) (h₃ : IsGen L G.D₀ (x, G.mul ζ n)) :
    G.lab (x + G.mul ζ n) ∈ L'.acl M (G.B ∪ {G.lab ζ, G.lab x} ∪ {G.lab (x + n)}) := by
  set S := G.B ∪ {G.lab ζ, G.lab x} ∪ {G.lab (x + n)}
  have hS : S ⊆ L'.acl M S := (L'.acl M).le_closure S
  have key : ∀ {a b m : M}, a ∈ L'.acl M S → b ∈ L'.acl M S → m ∈ L'.acl M (G.B ∪ {a, b}) →
      m ∈ L'.acl M S := fun ha hb hm => by
    refine mem_closure_trans (union_subset ?_ ?_) hm
    · exact (subset_union_left.trans subset_union_left).trans hS
    · rintro _ (rfl | rfl)
      exacts [ha, hb]
  have hζS : G.lab ζ ∈ L'.acl M S := hS (.inl (.inr (.inl rfl)))
  have hxS : G.lab x ∈ L'.acl M S := hS (.inl (.inr (.inr rfl)))
  have e₁ : G.lab n ∈ L'.acl M S := key hxS (hS (.inr rfl)) (G.lab_mem_acl hx hn h₁).2.2
  exact key hxS (key hζS e₁ (G.lab_mat ζ hζ n hn h₂)) (G.lab_add x hx _ (mul_mem_mon hζ hn) h₃)

end LabelField

namespace GermGroup

variable {G : BP.LabelField} {F : Frame G.toLabelGroup} (Γ : GermGroup F) {D : Set K}
  {ζ n n' : Fin d → K}

/-- Let `n` be generic. If the pair `(γ n, γ (mat ζ * n))` belongs to a set that is definable in
`M`, then so do the pairs `(γ n', γ (mat ζ * n'))` for all `n'` near `n`. -/
theorem mem_of_mem_mon {A : Set M} {E : Set (Γ.V × Γ.V)} (hA : Γ.A₃ ⊆ A)
    (hAD : BP.crds A ⊆ L.dcl K D) (hD : Γ.D₃ ⊆ L.dcl K D) (hζD : crd ζ ⊆ L.dcl K D) (hDκ : #D < κ)
    (hE : letI := (Γ.interp.toSort Γ.isOver).plotSpace; L'.IsDefinableSetOver A E)
    (hζ : ζ ∈ mon L G.D₀ (0 : Fin d → K)) (hn : n ∈ mon L Γ.D₃ (0 : Fin d → K)) (hg : IsGen L D n)
    (h : (Γ.γ n, Γ.γ (G.mul ζ n)) ∈ E) (hn' : n' ∈ mon L (D ∪ crd n) n) :
    (Γ.γ n', Γ.γ (G.mul ζ n')) ∈ E := by
  have hle := (L.dcl K).le_closure
  obtain ⟨P, hP, hPE⟩ := Γ.exists_definableOver_γ hA hAD hD hE
  have hG : G.D₀ ⊆ L.dcl K D := (F.D₀_subset.trans Γ.D₂_subset).trans hD
  have hn'₀ : n' ∈ mon L Γ.D₃ (0 : Fin d → K) :=
    mem_mon_zero_of_mem_mon (hD.trans ((L.dcl K).monotone subset_union_left)) hn hn'
  rw [← hPE n hn _ (LabelField.mul_mem_mon hζ hn)] at h
  rw [← hPE n' hn'₀ _ (LabelField.mul_mem_mon hζ hn'₀)]
  exact hg.of_mem_mon BP.big hDκ (hP.comp (DefinableOver.id.prodMk
    (LabelField.definableOver_mul hG hζD))) h (hle _) hn'

/-- There is a definable subset of `V × V` with finite fibres over the first coordinate that
contains the pairs `(γ n', γ (mat ζ * n'))` for all `n'` near some infinitesimal `n`. -/
theorem exists_correspondence (hζ : ζ ∈ mon L G.D₀ (0 : Fin d → K)) (hgen : IsGen L Γ.D₃ ζ) :
    ∃ (E : Set (Γ.V × Γ.V)) (N₁ : ℕ) (D : Set K) (n : Fin d → K),
      (letI := (Γ.interp.toSort Γ.isOver).plotSpace;
        L'.IsDefinableSetOver (Set.univ : Set M) E) ∧
      (∀ g, {g' | (g, g') ∈ E}.encard ≤ N₁) ∧ #D < κ ∧ Γ.D₃ ∪ crd ζ ⊆ D ∧
      n ∈ mon L Γ.D₃ (0 : Fin d → K) ∧
      ∀ n' ∈ mon L D n, (Γ.γ n', Γ.γ (G.mul ζ n')) ∈ E := by
  let _ := F.sort.plotSpace
  have hle := (L.dcl K).le_closure
  have hG₃ : G.D₀ ⊆ Γ.D₃ := F.D₀_subset.trans Γ.D₂_subset
  have hκ : #(Γ.D₃ ∪ crd ζ : Set K) < κ := BP.big.mk_union_lt Γ.small (BP.big.mk_crd_lt ζ)
  -- a generic point `x` near `x₃`, and `n` generic over `ζ` and `x`
  obtain ⟨x, hfin, hx, hgx⟩ := ((F.tendsto_pt.eventually Γ.rel_finite).and (F.eventually_gen
    (P := fun x => x ∈ mon L F.D₂ F.x₃ ∧ IsGen L (Γ.D₃ ∪ crd ζ) x) hκ
      fun x hx hg => ⟨hx, hg⟩)).exists
  have hκ' : #(Γ.D₃ ∪ crd ζ ∪ crd x : Set K) < κ := BP.big.mk_union_lt hκ (BP.big.mk_crd_lt x)
  obtain ⟨n, hn, hgn⟩ := BP.big.exists_mem_mon_isGen Γ.small hκ' (0 : Fin d → K)
  set D := Γ.D₃ ∪ crd ζ ∪ crd x
  have hD₃ : Γ.D₃ ⊆ L.dcl K D := (subset_union_left.trans subset_union_left).trans (hle _)
  have hζD : crd ζ ⊆ L.dcl K D := (subset_union_right.trans subset_union_left).trans (hle _)
  have hxD : crd x ⊆ L.dcl K D := subset_union_right.trans (hle _)
  have hD₂ : F.D₂ ⊆ L.dcl K D := Γ.D₂_subset.trans hD₃
  have hD₀ : G.D₀ ⊆ L.dcl K D := hG₃.trans hD₃
  have hfD : ∀ k, crd (F.f k) ⊆ L.dcl K D := fun k => (F.f_crd k).trans (dcl_subset_dcl hD₂)
  have hm : G.mul ζ n ∈ mon L Γ.D₃ (0 : Fin d → K) := LabelField.mul_mem_mon hζ hn
  have hmon : ∀ {k}, k ∈ mon L Γ.D₃ (0 : Fin d → K) → k ∈ mon L G.D₀ (0 : Fin d → K) := fun hk =>
    mon_subset_mon (hG₃.trans (hle _)) _ hk
  have hgm : IsGen L D (G.mul ζ n) := LabelField.isGen_mul hζ hD₀ hζD hgn
  -- the label of `x + f₁ + mat ζ * n` is algebraic over that of `x + f₁ + n` and fixed elements
  have hx' : x + F.f 0 ∈ mon L G.D₀ (0 : Fin d → K) := by
    simpa using add_mem_mon (F.mem_mon_zero hx) (F.f_mem 0)
  have hgx' : IsGen L G.D₀ (x + F.f 0) :=
    (hgx.add_right ((F.f_crd 0).trans (dcl_subset_dcl ((Γ.D₂_subset.trans subset_union_left).trans
      (hle _))))).mono ((hG₃.trans subset_union_left).trans (hle _))
  have hx'D : G.D₀ ∪ crd (x + F.f 0) ⊆ L.dcl K D := union_subset hD₀ (crd_add_subset hxD (hfD 0))
  set A := Γ.A₃ ∪ (range (G.pair F.f x) ∪ {G.lab ζ})
  have hA : BP.crds A ⊆ L.dcl K D := by
    rw [crds_union, crds_union, crds_singleton]
    exact union_subset (Γ.crds_A₃.trans (dcl_subset_dcl hD₃)) (union_subset
      (G.crds_range_pair_subset hD₀ hfD hxD)
        ((G.crd_lab_subset ζ).trans (dcl_subset_dcl (union_subset hD₀ hζD))))
  obtain ⟨S, N, hS, hpS, hN⟩ : ∃ (S : Set ((Fin 1 → M) × M)) (N : ℕ), L'.IsDefinableSetOver A S ∧
      ((fun _ => G.lab (x + F.f 0 + n)), G.lab (x + F.f 0 + G.mul ζ n)) ∈ S ∧
        ∀ u, {y | (u, y) ∈ S}.encard ≤ N := by
    refine exists_definable_of_mem_acl ((L'.acl M).monotone ?_ (LabelField.lab_add_mul_mem_acl hζ
      hx' (hmon hn) (isGen_prod_iff.2 ⟨hgx', hgn.mono hx'D⟩) (isGen_prod_iff.2
        ⟨hgen.mono (hG₃.trans (hle _)), hgn.mono (union_subset hD₀ hζD)⟩)
          (isGen_prod_iff.2 ⟨hgx', hgm.mono hx'D⟩)))
    refine union_subset_union (union_subset ((F.B_subset.trans Γ.A_subset).trans
      subset_union_left) ?_) ?_
    · rintro _ (rfl | rfl)
      · exact .inr (.inr rfl)
      · exact .inr (.inl ⟨0, rfl⟩)
    · rintro _ rfl
      exact ⟨0, rfl⟩
  -- the correspondence consists of the pairs of elements that relate the class of `x` to classes of
  -- pairs in `X` whose first components are related by `S`
  let _ := (Γ.interp.toSort Γ.isOver).plotSpace
  let R : (Γ.V × Γ.V) × (Fin 2 → M) × (Fin 2 → M) → Prop := fun q =>
    (q.2.1 ∈ F.X ∧ q.2.2 ∈ F.X) ∧ ((fun _ => q.2.1 0), q.2.2 0) ∈ S ∧
      Γ.rel q.1.1 (F.pt x) (F.cls q.2.1) ∧ Γ.rel q.1.2 (F.pt x) (F.cls q.2.2)
  have hA₃ : Γ.A₃ ⊆ A := subset_union_left
  have hR : L'.DefinableOver A R := by
    have hX := F.definable_X.mono (Γ.A_subset.trans hA₃)
    have hcls := F.definableOver_cls.mono (Γ.A_subset.trans hA₃)
    have hrel := Γ.definableOver_rel.mono hA₃
    have hpt : L'.DefinableOver A fun _ : (Γ.V × Γ.V) × (Fin 2 → M) × (Fin 2 → M) => F.pt x :=
      hcls.comp (DefinableOver.const_tuple fun i => (L'.dcl M).le_closure _ (.inr (.inl ⟨i, rfl⟩)))
    refine ((DefinableOver.comp hX (by fun_prop)).and (DefinableOver.comp hX (by fun_prop))).and
      ((DefinableOver.comp hS (by fun_prop)).and ((hrel.comp ((hpt.prodMk (hcls.comp ?_)).prodMk
        ?_)).and (hrel.comp ((hpt.prodMk (hcls.comp ?_)).prodMk ?_)))) <;> fun_prop
  have hE : L'.IsDefinableSetOver A {p : Γ.V × Γ.V | ∃ w, ∃ w', R (p, w, w')} :=
    DefinableOver.exists_tuple (DefinableOver.exists_tuple (hR.comp (by fun_prop)))
  refine ⟨_, F.inv.m₀ * F.r * (N * (F.m * F.inv.m₀)), D ∪ crd n, n, hE.mono (subset_univ A),
    fun g => ?_, BP.big.mk_union_lt hκ' (BP.big.mk_crd_lt n),
    subset_union_left.trans subset_union_left, hn, fun n' hn' => ?_⟩
  · rw [Nat.cast_mul (F.inv.m₀ * F.r), Nat.cast_mul N, Nat.cast_mul F.m]
    refine (encard_le_encard ?_).trans (encard_biUnion_le_mul (F.encard_cls_le (hfin.1 g))
      fun w _ => encard_biUnion_le_mul (hN fun _ => w 0) fun v _ => encard_biUnion_le_mul
        (F.fibre v) fun w' _ => hfin.2 (F.cls w'))
    rintro g' ⟨w, w', ⟨hw, hw'⟩, h₂, h₃, h₄⟩
    exact mem_biUnion (x := w) ⟨hw, h₃⟩ (mem_biUnion (x := w' 0) h₂ (mem_biUnion (x := w')
      ⟨hw', rfl⟩ h₄))
  · refine Γ.mem_of_mem_mon hA₃ hA hD₃ hζD hκ' hE hζ hn hgn ?_ hn'
    have hadd : ∀ {k}, k ∈ mon L Γ.D₃ (0 : Fin d → K) → IsGen L D k →
        G.pair F.f (x + k) ∈ F.X ∧ Γ.rel (Γ.γ k) (F.pt x) (F.cls (G.pair F.f (x + k))) := by
      intro k hk hg
      refine ⟨F.mem_X _ ?_, Γ.rel_γ k hk x hx ?_⟩
      · simpa using add_mem_mon hx (mon_subset_mon (Γ.D₂_subset.trans (hle _)) _ hk)
      · have h₁ : IsGen L (Γ.D₃ ∪ crd ζ) (k, x) :=
          isGen_prod_comm.1 (isGen_prod_iff.2 ⟨hgx, hg⟩)
        exact (isGen_prod_iff.1 h₁).2.mono ((union_subset_union_left _
          (Γ.D₂_subset.trans subset_union_left)).trans (hle _))
    refine ⟨G.pair F.f (x + n), G.pair F.f (x + G.mul ζ n), ⟨(hadd hn hgn).1, (hadd hm hgm).1⟩, ?_,
      (hadd hn hgn).2, (hadd hm hgm).2⟩
    have h₁ : ∀ k, G.pair F.f (x + k) 0 = G.lab (x + F.f 0 + k) := fun k => by
      rw [add_right_comm]
      rfl
    change ((fun _ => G.pair F.f (x + n) 0), G.pair F.f (x + G.mul ζ n) 0) ∈ S
    rw [h₁, h₁]
    exact hpS

/-- Let `ζ` be an infinitesimal element that is generic over the parameters of the group `V`. There
is a definable endomorphism `φ` of `V` such that `φ (γ n) = γ (N * mat ζ * n)` for some number
`N ≥ 1` and all infinitesimal `n`. -/
theorem exists_hom {ζ : Fin d → K} (hζ : ζ ∈ mon L G.D₀ (0 : Fin d → K))
    (hgen : IsGen L Γ.D₃ ζ) : ∃ (N : ℕ) (φ : Γ.V →* Γ.V) (D₄ : Set K), 0 < N ∧
      Γ.interp.DefinableHom φ ∧ #D₄ < κ ∧ Γ.D₃ ∪ crd ζ ⊆ D₄ ∧
      ∀ n ∈ mon L D₄ (0 : Fin d → K),
        φ (Γ.γ n) = Γ.γ (N • (Matrix.of (G.mat ζ)).mulVec n) := by
  let π := Γ.interp.toSort Γ.isOver
  let _ := π.plotSpace
  have hle := (L.dcl K).le_closure
  have hπ : π.IsStronglyMinimal :=
    (InterpGroup.isStronglyMinimal_toSort_iff _ Γ.isOver).2 Γ.stronglyMinimal
  obtain ⟨E, N₁, D, n, hE, hN₁, hD, hD₃, hn, hnE⟩ := Γ.exists_correspondence hζ hgen
  have hinf : ∀ {D' : Set K} (x : Fin d → K), #D' < κ → Γ.D₃ ⊆ L.dcl K D' →
      x ∈ mon L Γ.D₃ (0 : Fin d → K) →
        ((fun k => Γ.γ (x + k)) '' mon L D' (0 : Fin d → K)).Infinite := by
    intro D' x hD' h hx
    refine (infinite_mon BP hD').image fun k hk l hl hkl => add_right_injective x ?_
    exact Γ.γ_inj (by simpa using add_mem_mon hx (mon_subset_mon h _ hk))
      (by simpa using add_mem_mon hx (mon_subset_mon h _ hl)) hkl
  -- decompose the correspondence into minimal sets, which are definable over finitely many elements
  have hEinf : E.Infinite := by
    refine Set.Infinite.of_image Prod.fst ((hinf n hD (subset_union_left.trans (hD₃.trans
      (hle _))) hn).mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, hnE _ (by simpa using add_mem_mon (mem_mon_self n) hk), rfl⟩
  obtain ⟨r, P, -, hPE, -, hP⟩ := exists_minimal_partition hE hEinf (hπ.not_exists_disjoint hN₁)
  choose A₀ hA₀ hPA using fun i => π.exists_finite_isDefinableSetOver (hP i).1
  set D' := D ∪ BP.crds (⋃ i, A₀ i)
  have hD' : #D' < κ :=
    BP.big.mk_union_lt hD (BP.big.mk_lt_of_finite (finite_crds (finite_iUnion hA₀)))
  have hDD' : D ⊆ L.dcl K D' := subset_union_left.trans (hle _)
  -- one of these sets contains the pairs for all elements near some generic element `n₁`
  obtain ⟨n₁, hn₁, hg₁⟩ := BP.big.exists_mem_mon_isGen hD hD' n
  have hn₁' : n₁ ∈ mon L Γ.D₃ (0 : Fin d → K) :=
    mem_mon_zero_of_mem_mon ((subset_union_left.trans hD₃).trans (hle _)) hn hn₁
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hPE.symm ▸ hnE n₁ hn₁ : (Γ.γ n₁, Γ.γ (G.mul ζ n₁)) ∈ ⋃ i, P i)
  set D₄ := D' ∪ crd n₁
  have hD₄ : #D₄ < κ := BP.big.mk_union_lt hD' (BP.big.mk_crd_lt n₁)
  have hD₃₄ : Γ.D₃ ∪ crd ζ ⊆ D₄ := (hD₃.trans subset_union_left).trans subset_union_left
  have h₃₄ : Γ.D₃ ⊆ L.dcl K D₄ := (subset_union_left.trans hD₃₄).trans (hle _)
  have key : ∀ k ∈ mon L D₄ (0 : Fin d → K),
      (Γ.γ (n₁ + k), Γ.γ (G.mul ζ (n₁ + k))) ∈ P i := by
    intro k hk
    refine Γ.mem_of_mem_mon (A := Γ.A₃ ∪ A₀ i) subset_union_left ?_
      ((subset_union_left.trans hD₃).trans hDD') ((subset_union_right.trans hD₃).trans hDD') hD'
        (hPA i) hζ hn₁' hg₁ hi (by simpa using add_mem_mon (mem_mon_self n₁) hk)
    rw [crds_union]
    refine union_subset (Γ.crds_A₃.trans (dcl_subset_dcl ((subset_union_left.trans hD₃).trans
      hDD'))) (Subset.trans ?_ (subset_union_right.trans (hle _)))
    exact BP.crds_mono (subset_iUnion A₀ i)
  -- so the general lemma on the stabilizer can be applied
  have hmem : ∀ {k}, k ∈ mon L D₄ (0 : Fin d → K) → k ∈ mon L Γ.D₃ (0 : Fin d → K) := fun hk =>
    mon_subset_mon h₃₄ _ hk
  let T : Set (Γ.V × Γ.V) := (fun k => (Γ.γ k, Γ.γ (G.mul ζ k))) '' mon L D₄ (0 : Fin d → K)
  have hT : (Prod.fst '' T).Infinite := by
    refine (hinf 0 hD₄ h₃₄ (mem_mon_self 0)).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by simp⟩
  have hTP : ∀ t ∈ T, {p | p ∈ P i ∧ t * p ∈ P i}.Infinite := by
    rintro _ ⟨k, hk, rfl⟩
    refine Set.Infinite.of_image Prod.fst ((hinf n₁ hD₄ h₃₄ hn₁').mono ?_)
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨_, ⟨key l hl, ?_⟩, rfl⟩
    have h₁ : n₁ + l ∈ mon L Γ.D₃ (0 : Fin d → K) := by
      simpa using add_mem_mon hn₁' (hmem hl)
    have h₂ := key (k + l) (by simpa using add_mem_mon hk hl)
    rwa [add_left_comm, Γ.γ_add k (hmem hk) _ h₁, G.mul_add, Γ.γ_add _ (LabelField.mul_mem_mon hζ
      (hmem hk)) _ (LabelField.mul_mem_mon hζ h₁)] at h₂
  have hPN : ∀ x, {y | (x, y) ∈ P i}.encard ≤ N₁ := fun x => by
    refine (encard_le_encard ?_).trans (hN₁ x)
    exact fun y hy => (hPE ▸ mem_iUnion.2 ⟨i, hy⟩ : (x, y) ∈ E)
  obtain ⟨N, φ, hN, hφ, hφγ⟩ := exists_monoidHom_of_minimal hπ
    (Γ.isOver.definableOver_mul.mono (subset_univ _)) (hP i).1 hPN (hP i).2.2 hT hTP
  refine ⟨N, φ, D₄, hN, (InterpGroup.definableHom_iff Γ.isOver).2 hφ, hD₄, hD₃₄, fun k hk => ?_⟩
  exact (hφγ _ ⟨k, hk, rfl⟩).trans (Γ.γ_nsmul (LabelField.mul_mem_mon hζ (hmem hk)) N).symm

/-- There are a definable family of endomorphisms of `V` and an element `v₀` of infinite order such
that the images of `v₀` under the members of the family form an infinite set. -/
theorem exists_family : ∃ (m : ℕ) (C : Set (Fin m → M)) (φ : (Fin m → M) → Γ.V →* Γ.V)
    (v₀ : Γ.V), (Set.univ : Set M).Definable L' C ∧
      ((Set.univ : Set M).Definable L' {z : Fin m ⊕ (Fin Γ.interp.n ⊕ Fin Γ.interp.n) → M |
        z ∘ Sum.inl ∈ C ∧ (z ∘ Sum.inr ∘ Sum.inl ∈ Γ.interp.carrier ∧
          z ∘ Sum.inr ∘ Sum.inr ∈ Γ.interp.carrier) ∧
          φ (z ∘ Sum.inl) (Γ.interp.proj (z ∘ Sum.inr ∘ Sum.inl)) =
            Γ.interp.proj (z ∘ Sum.inr ∘ Sum.inr)}) ∧
      ¬ IsOfFinOrder v₀ ∧ {φ c v₀ | c ∈ C}.Infinite := by
  let _ := (Γ.interp.toSort Γ.isOver).plotSpace
  have hle := (L.dcl K).le_closure
  have hG₃ : G.D₀ ⊆ Γ.D₃ := F.D₀_subset.trans Γ.D₂_subset
  have hκ₀ : #G.D₀ < κ := (Cardinal.mk_le_mk_of_subset hG₃).trans_lt Γ.small
  obtain ⟨ζ, hζ, hgζ⟩ := BP.big.exists_mem_mon_isGen hκ₀ Γ.small (0 : Fin d → K)
  obtain ⟨N, φ₀, D₄, hN, hφ₀, hD₄, hD₃₄, hφγ⟩ := Γ.exists_hom hζ hgζ
  obtain ⟨m, C, φ, hC, hgr, ⟨c₀, hc₀, hφc⟩, hrel⟩ :=
    InterpGroup.exists_family_of_monoidHom Γ.isOver hφ₀
  -- a neighbourhood `Q` of `0` on which `γ` is injective, such that `ζ` is generic over the
  -- parameters `D'` of `Q`
  obtain ⟨D', hD₃', hD', hgζ', Q, hQ, hQγ, hQd⟩ :=
    hgζ.exists_definable_nhds BP.big Γ.small (0 : Fin d → K)
      ((BP.big.isOpen_mon Γ.small 0).mem_nhds (mem_mon_self 0))
  -- an infinitesimal element `n₀` that is generic over all these parameters
  have hκ : #(D₄ ∪ D' : Set K) < κ := BP.big.mk_union_lt hD₄ hD'
  obtain ⟨n₀, hn₀, hg₀⟩ := BP.big.exists_mem_mon_isGen hκ hκ (0 : Fin d → K)
  have hmem : ∀ {n : Fin d → K}, n ∈ mon L (D₄ ∪ D') (0 : Fin d → K) →
      n ∈ mon L Γ.D₃ (0 : Fin d → K) := fun hn =>
    mon_subset_mon ((subset_union_left.trans hD₃₄).trans (subset_union_left.trans (hle _))) _ hn
  refine ⟨m, C, φ, Γ.γ n₀, hC, hgr, fun h => ?_, fun hfin => ?_⟩
  · -- `γ` is injective, and no positive multiple of `n₀` is `0`
    obtain ⟨j, hj, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h₁ : j • n₀ = 0 := Γ.γ_inj (nsmul_mem_mon (hmem hn₀) j) (mem_mon_self 0) (by
      rw [Γ.γ_nsmul (hmem hn₀), h, Γ.γ_zero])
    rw [← Nat.cast_smul_eq_nsmul K, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hj.ne')] at h₁
    exact disjoint_left.1 hg₀.2.disjoint_closure_base (mem_range_self (⟨0, BP.d_pos⟩ : Fin d))
      (h₁ ▸ DefinableOver.mem_dcl .zero)
  -- otherwise `mat ζ * n₀` would be definable over `n₀` and `D'`
  obtain ⟨P, hP, hPγ⟩ := Γ.exists_definableOver_γ subset_rfl Γ.crds_A₃ (hle _) hrel
  have hmul : G.mul ζ n₀ ∈ mon L (D₄ ∪ D') (0 : Fin d → K) := LabelField.mul_mem_mon hζ hn₀
  have hNmul : N • G.mul ζ n₀ ∈ mon L (D₄ ∪ D') (0 : Fin d → K) := nsmul_mem_mon hmul N
  have hn₀' : n₀ ∈ mon L G.D₀ (0 : Fin d → K) := mon_subset_mon (hG₃.trans (hle _)) _ (hmem hn₀)
  refine G.mat_notMem D' (hG₃.trans hD₃') hD' n₀ hn₀' ζ hζ ?_ (crd_subset_of_finite
    (S := {y | N • y ∈ Q ∧ P (n₀, N • y)}) ?_ ?_ ?_)
  · exact isGen_prod_comm.1 (isGen_prod_iff.2 ⟨hgζ', hg₀.mono ((union_subset subset_union_right
      ((subset_union_right.trans hD₃₄).trans subset_union_left)).trans (hle _))⟩)
  · have h₁ : L.DefinableOver (D' ∪ crd n₀) fun y : Fin d → K => N • y := by
      have hN' : (N : K) ∈ L.dcl K (D' ∪ crd n₀) := natCast_mem_dcl N
      simp_rw [← Nat.cast_smul_eq_nsmul K]
      fun_prop (disch := assumption)
    have h₂ : L.DefinableOver (D' ∪ crd n₀) fun _ : Fin d → K => n₀ :=
      DefinableOver.const_point (subset_union_right.trans (hle _))
    exact DefinableOver.and (DefinableOver.comp (hQd.mono subset_union_left) h₁)
      ((hP.mono (hD₃'.trans subset_union_left)).comp (h₂.prodMk h₁))
  · refine hfin.of_injOn (f := fun y => Γ.γ (N • y)) ?_ ?_
    · rintro y ⟨hy, hPy⟩
      exact (hPγ n₀ (hmem hn₀) _ (hQγ hy)).1 hPy
    · intro y hy y' hy' h
      have h := Γ.γ_inj (hQγ hy.1) (hQγ hy'.1) h
      rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at h
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hN.ne') h
  · refine ⟨mon_subset (D := D') ?_ hQd hQ (mon_subset_mon (subset_union_right.trans (hle _)) _
      hNmul), (hPγ n₀ (hmem hn₀) _ (hmem hNmul)).2 ⟨c₀, hc₀, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩
      exact DefinableOver.mem_dcl .zero
    · rw [hφc]
      exact hφγ n₀ (mon_subset_mon (subset_union_left.trans (hle _)) _ hn₀)

end GermGroup

end BigPair

end P0010
