module

public import Formalized.P0010.Setup.Basic
import Formalized.Common.ElementaryDefinable
import Formalized.Common.ElementaryTransfer
import Formalized.Common.Generic.Injection
import Formalized.Common.Generic.Nhds
import Formalized.Common.Trichotomy.StronglyMinimal
import Formalized.P0010.Setup.Extension
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# Coordinates for the big strongly minimal structure

Let `K` and `M₁` be as in `P0010.Extension`: `K` is a saturated o-minimal field, and the elements of
the strongly minimal structure `M₁` are represented by tuples from `K`, of length `n`. This file
constructs the remaining parts of `P0010.Setup` (`P0010.Extension.exists_setup`).

* *Points of `K ^ d`* (`P0010.Extension.exists_bigPair`). Let `d` be the maximal dimension of the
  tuples that represent the elements of `M₁`, that is, the maximal number of independent
  coordinates. The number `d` is positive since `M₁` is infinite. So there is an injective map from
  `M₁` to `K ^ d` that is definable without parameters (`IsBig.exists_definableOver_injOn`). If the
  tuple of an element of `M₁` has dimension `d`, then the image of this element in `K ^ d` has
  dimension `d` as well, so it is a generic point, and hence an interior point of the image of `M₁`.
  Elements of `M` are sent to points of `R ^ d`, and an element that is sent to a point of `R ^ d`
  belongs to `M`, because all elements of `K` that are definable over `R` belong to `R`.
* *An excellent family.* Since `M` is not locally modular, there is a definable family of plane
  curves in `M` whose set of parameters has rank two. The conditions on this family are expressed by
  formulas, so the same formulas define such a family in the elementary extension `M₁` of `M`.
  Hence there is an excellent family in `M₁` (`exists_excellentFamily`).
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w w'

namespace P0010

/-! ### The excellent family -/

/-- A set of rank one in the plane is infinite, and only finitely many vertical lines have an
infinite intersection with it. -/
private theorem infinite_and_finite_of_hasRank_one {N : Type w} {D : Set (Fin 2 → N)}
    (h : HasRank 1 D) : D.Infinite ∧ {x | {y | ![x, y] ∈ D}.Infinite}.Finite := by
  constructor
  · obtain ⟨σ, hσ⟩ := h.1
    refine fun hfin => hσ (((hfin.image fun P : Fin 2 → N => P ∘ σ).image fun v => v 0).subset ?_)
    rintro a ⟨v, hv⟩
    exact ⟨_, hv, rfl⟩
  · by_contra hinf
    refine h.2 ⟨id, Set.Infinite.mono (fun x hx => ?_) hinf⟩
    exact Set.Infinite.mono (fun y hy => ⟨![], _, hy, rfl⟩) hx

/-- Let `N` be an elementary extension of the strongly minimal structure `M`. If there is in `M` a
definable family of plane curves as in the definition of local modularity, then there is an
excellent family in `N`. -/
private theorem exists_excellentFamily_of_formulas {Λ : Language.{u, v}} {M : Type w'} {N : Type w}
    [Λ.Structure M] [Λ.Structure N] (j : M ↪ₑ[Λ] N) (hM : Λ.IsStronglyMinimal M)
    (hsmall : ∀ A : Set N, A.Finite → Λ.acl N A ≠ Set.univ) {k : ℕ} (φ : Λ.Formula (Fin k))
    (ψ : Λ.Formula (Fin k ⊕ Fin 2)) (h₁ : HasRank 2 {s : Fin k → M | φ.Realize s})
    (h₂ : ∀ s : Fin k → M, φ.Realize s → HasRank 1 {P : Fin 2 → M | ψ.Realize (Sum.elim s P)})
    (h₃ : ∀ s : Fin k → M, φ.Realize s → {s' : Fin k → M | φ.Realize s' ∧
      {P : Fin 2 → M | ψ.Realize (Sum.elim s P) ∧ ψ.Realize (Sum.elim s' P)}.Infinite}.Finite) :
    Nonempty (ExcellentFamily Λ N) := by
  have hMN := j.elementarilyEquivalent
  have hN := hMN.isStronglyMinimal_iff.1 hM
  -- a condition that holds for all tuples from `M` holds for all tuples from `N`
  have key (θ : Λ.Formula (Fin k)) (h : ∀ v : Fin k → M, θ.Realize v) (v : Fin k → N) :
      θ.Realize v :=
    j.forall_of_forall_comp ((definableOver_iff_definable.2 (empty_definable_iff.2
      ⟨θ, rfl⟩)).mono (empty_subset _)) (fun v => (j.map_formula θ v).2 (h v)) v
  -- the curves of the family in `N` have rank one
  have h₂' (s : Fin k → N) (hs : φ.Realize s) :
      HasRank 1 {P : Fin 2 → N | ψ.Realize (Sum.elim s P)} := by
    obtain ⟨θ₁, h₄, h₄'⟩ := hM.exists_formula_rankGE hMN ψ 1
    obtain ⟨θ₂, h₅, h₅'⟩ := hM.exists_formula_rankGE hMN ψ 2
    have h := key (φ.imp (θ₁ ⊓ θ₂.not)) (fun v => by
      rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, h₄, h₅]
      exact h₂ v) s
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, h₄', h₅'] at h
    exact h hs
  -- every curve has an infinite intersection with only finitely many others
  have h₃' (s : Fin k → N) (hs : φ.Realize s) : {s' : Fin k → N | φ.Realize s' ∧
      {P : Fin 2 → N | ψ.Realize (Sum.elim s P) ∧ ψ.Realize (Sum.elim s' P)}.Infinite}.Finite := by
    obtain ⟨χ, h₄, h₄'⟩ := hM.exists_formula_infinite hMN (α := Fin k ⊕ Fin k)
      (ψ.relabel (Sum.map Sum.inl id) ⊓ ψ.relabel (Sum.map Sum.inr id))
    obtain ⟨ω, h₅, h₅'⟩ := hM.exists_formula_infinite hMN (φ.relabel Sum.inr ⊓ χ)
    simp only [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inr,
      Function.comp_id] at h₄ h₄' h₅ h₅'
    have h := key (φ.imp ω.not) (fun v => by
      rw [Formula.realize_imp, Formula.realize_not, h₅, not_infinite]
      simpa only [h₄, Sum.elim_comp_inl, Sum.elim_comp_inr] using h₃ v) s
    rw [Formula.realize_imp, Formula.realize_not, h₅', not_infinite] at h
    simpa only [h₄', Sum.elim_comp_inl, Sum.elim_comp_inr] using h hs
  -- the set of parameters has rank two
  have h₁' (m : ℕ) : RankGE m {s : Fin k → N | φ.Realize s} ↔
      RankGE m {s : Fin k → M | φ.Realize s} := by
    obtain ⟨θ, h₄, h₄'⟩ := hM.exists_formula_rankGE hMN (α := Fin 0) (φ.relabel Sum.inr) m
    simp only [Formula.realize_relabel, Sum.elim_comp_inr] at h₄ h₄'
    rw [← h₄ ![], ← h₄' (j ∘ ![]), j.map_formula]
  have hS : Λ.IsDefinableSetOver (∅ : Set N) {s : Fin k → N | φ.Realize s} :=
    isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩)
  have hC : Λ.DefinableOver (∅ : Set N) fun s : Fin k → N =>
      {p : N × N | ψ.Realize (Sum.elim s ![p.1, p.2])} := by
    have h : Λ.DefinableOver (∅ : Set N) fun v : Fin k ⊕ Fin 2 → N => ψ.Realize v :=
      definableOver_iff_definable.2 (empty_definable_iff.2 ⟨ψ, rfl⟩)
    exact .ofPred (h.comp (g := fun p : (Fin k → N) × (N × N) => Sum.elim p.1 ![p.2.1, p.2.2])
      (by fun_prop))
  have hinj : Function.Injective fun p : N × N => ![p.1, p.2] := fun p q h =>
    Prod.ext (congrFun h 0) (congrFun h 1)
  refine exists_excellentFamily hN hsmall hS hC (fun s hs => ?_) (fun s hs => ?_) ?_
  · obtain ⟨h₄, h₅⟩ := infinite_and_finite_of_hasRank_one (h₂' s hs)
    refine ⟨fun hfin => h₄ ((hfin.image fun p => ![p.1, p.2]).subset fun P hP => ?_), h₅⟩
    have h : ![P 0, P 1] = P := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine ⟨(P 0, P 1), ?_, h⟩
    change ψ.Realize (Sum.elim s ![P 0, P 1])
    rwa [h]
  · refine (h₃' s hs).subset fun s' hs' => ⟨hs'.1, ?_⟩
    refine (hs'.2.image (f := fun p : N × N => ![p.1, p.2]) hinj.injOn).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  · have hr := fun m => hN.rankGE_iff (A := ∅) (fun F hF => by
      rw [empty_union]; exact hsmall F hF) hS m
    obtain ⟨s, hs, h₄⟩ := (hr 2).1 ((h₁' 2).2 h₁.1)
    refine ⟨s, hs, le_antisymm ?_ h₄⟩
    by_contra h₅
    exact h₁.2 ((h₁' 3).1 ((hr 3).2 ⟨s, hs, not_le.1 h₅⟩))

/-! ### The points of `K ^ d` -/

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

namespace Extension

variable {I : InducedReduct L R L' M} (X : Extension I)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The image of `M₁` is definable without parameters. -/
theorem isDefinableSetOver_range_inc :
    X.L₁.IsDefinableSetOver (∅ : Set X.K) (range X.inc) := by
  have h := X.definable_inc 1 Set.univ (.const_prop True)
  refine (congrArg (X.L₁.DefinableOver (∅ : Set X.K)) (funext fun y => propext ?_)).mp
    (DefinableOver.comp h (g := fun (y : Fin I.n → X.K) p => y p.2) (by fun_prop))
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x 0, funext fun l => (hx 0 l).symm⟩,
    fun ⟨x, hx⟩ => ⟨fun _ => x, mem_univ _, fun i l => (congrFun hx l).symm⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The elements of `K` that are definable over `R` belong to `R`. -/
theorem dcl_range : X.L₁.dcl X.K (range X.j) = range X.j :=
  X.j.range.dcl_eq

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- There are a positive number `d` and a definable map of `K ^ n` to `K ^ d` that is injective on
the image of `M₁`, such that the image of `M₁` in `K ^ d` has an interior point. -/
theorem exists_map : ∃ d, 0 < d ∧ ∃ f : (Fin I.n → X.K) → Fin d → X.K,
    X.L₁.DefinableOver (∅ : Set X.K) f ∧ Function.Injective (fun m => f (X.inc m)) ∧
      (interior (range fun m => f (X.inc m))).Nonempty := by
  have hκ : #(∅ : Set X.K) < X.κ := by simpa using aleph0_pos.trans X.big.aleph0_lt
  have : Infinite X.M₁ := X.sm.1
  have hT := X.isDefinableSetOver_range_inc
  -- an element of maximal dimension
  obtain ⟨m, hm⟩ : ∃ m, ∀ m', dim X.L₁ (∅ : Set X.K) (X.inc m') ≤
      dim X.L₁ (∅ : Set X.K) (X.inc m) := by
    have hfin : (range fun m => dim X.L₁ (∅ : Set X.K) (X.inc m)).Finite := by
      refine (finite_Iic (Fintype.card (Idx X.K (Fin I.n → X.K)))).subset ?_
      rintro _ ⟨m, rfl⟩
      exact dim_le_card _
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_max_image _ id hfin (range_nonempty _)
    exact ⟨m, fun m' => hm _ (mem_range_self m')⟩
  -- the dimension is positive since `M₁` is infinite
  have hd : 0 < dim X.L₁ (∅ : Set X.K) (X.inc m) := by
    by_contra h
    refine (infinite_range_of_injective X.injective_inc) (X.big.finite_of_crd_subset hκ
      (hT.mono (empty_subset _)) ?_)
    rintro _ ⟨m', rfl⟩
    refine (isPregeometry_dcl.rk_eq_zero_iff (finite_crd _)).1 ?_
    exact Nat.eq_zero_of_le_zero ((hm m').trans (not_lt.1 h))
  obtain ⟨f, hf, hinj⟩ := X.big.exists_definableOver_injOn hd hT
    (by rintro _ ⟨m', rfl⟩; exact hm m')
  refine ⟨_, hd, f, hf, fun m₁ m₂ h => X.injective_inc (hinj ⟨m₁, rfl⟩ ⟨m₂, rfl⟩ h), f (X.inc m),
    mem_interior_iff_mem_nhds.2 ?_⟩
  -- the coordinates of `X.inc m` are definable over the coordinates of the image
  have h₁ : crd (X.inc m) ⊆ X.L₁.dcl X.K (∅ ∪ crd (f (X.inc m))) := by
    have hp : ∀ l, f (X.inc m) l ∈ X.L₁.dcl X.K (∅ ∪ crd (f (X.inc m))) := fun l =>
      (X.L₁.dcl X.K).le_closure _ (.inr (mem_range_self l))
    have hf' := hf.mono (empty_subset (∅ ∪ crd (f (X.inc m))))
    have hT' := hT.mono (empty_subset (∅ ∪ crd (f (X.inc m))))
    refine crd_subset_of_finite (S := {b | b ∈ range X.inc ∧ f b = f (X.inc m)}) ?_
      ((finite_singleton (X.inc m)).subset ?_) ⟨⟨m, rfl⟩, rfl⟩
    · change X.L₁.DefinableOver _ fun b => b ∈ range X.inc ∧ f b = f (X.inc m)
      fun_prop (disch := assumption)
    · rintro b ⟨hb, hb'⟩
      exact hinj hb ⟨m, rfl⟩ hb'
  -- so the image is a generic point
  have h₂ : IsGen X.L₁ (∅ : Set X.K) (f (X.inc m)) := by
    refine isGen_iff_dim.2 (le_antisymm (dim_le_card _) ?_)
    refine le_trans (le_of_eq ?_) (isPregeometry_dcl.rk_mono (finite_crd (f (X.inc m))) h₁)
    exact Fintype.card_fin _
  refine h₂.eventually X.big hκ (P := fun u => u ∈ range fun m => f (X.inc m)) ?_ ⟨m, rfl⟩
  have h₃ : X.L₁.DefinableOver (∅ : Set X.K) fun u : Fin _ → X.K =>
      ∃ b : Fin I.n → X.K, b ∈ range X.inc ∧ f b = u := by
    fun_prop (disch := assumption)
  refine (congrArg _ (funext fun u => propext ?_)).mp h₃
  exact ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨_, ⟨m, rfl⟩, h⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The elements of `M₁` can be represented by points of `K ^ d` such that there are interior
points. The elements of `M` are then represented by points of `R ^ d`, and all points of `R ^ d`
that represent an element of `M₁` represent an element of `M`. -/
theorem exists_bigPair : ∃ (d : ℕ) (BP : BigPair X.L₁ X.K X.κ X.L₂ X.M₁ d) (emb₀ : M → Fin d → R),
    (∀ x i, BP.emb (X.jM x) i = X.j (emb₀ x i)) ∧
    (∀ y : Fin d → R, (fun i => X.j (y i)) ∈ range BP.emb → ∃ x, emb₀ x = y) ∧
    (Set.univ : Set R).Definable L {z : Fin I.n ⊕ Fin d → R |
      z ∘ Sum.inl ∈ I.carrier ∧ emb₀ (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr} := by
  obtain ⟨d, hd, f, hf, hinj, hint⟩ := X.exists_map
  let BP : BigPair X.L₁ X.K X.κ X.L₂ X.M₁ d :=
    { big := X.big
      sm := X.sm
      d_pos := hd
      emb := fun m => f (X.inc m)
      injective := hinj
      definable := fun k S hS => by
        have hT := X.definable_inc k S hS
        have h : X.L₁.DefinableOver (∅ : Set X.K) fun z : Fin k × Fin d → X.K =>
            ∃ y : Fin k × Fin I.n → X.K, y ∈ {y : Fin k × Fin I.n → X.K | ∃ x ∈ S, ∀ i l,
              y (i, l) = X.inc (x i) l} ∧ ∀ i j, z (i, j) = f (fun l => y (i, l)) j := by
          fun_prop (disch := assumption)
        refine (congrArg _ (funext fun z => propext ?_)).mp h
        constructor
        · rintro ⟨y, ⟨x, hx, hy⟩, hz⟩
          refine ⟨x, hx, fun i j => (hz i j).trans ?_⟩
          exact congrArg (fun b => f b j) (funext (hy i))
        · rintro ⟨x, hx, hz⟩
          exact ⟨fun p => X.inc (x p.1) p.2, ⟨x, hx, fun i l => rfl⟩, hz⟩
      interior_nonempty := hint
      infinite_acl := X.infinite_acl }
  -- the map `f` sends points over `R` to points over `R`
  have h₀ (y : Fin I.n → R) (l : Fin d) : f (X.j ∘ y) l ∈ range X.j := by
    rw [← X.dcl_range]
    refine (X.L₁.dcl X.K).monotone (union_subset (empty_subset _) ?_)
      (hf.crd_subset (X.j ∘ y) (mem_range_self l))
    rw [crd_pi]
    exact range_comp_subset_range _ _
  choose f₀ hf₀ using h₀
  replace hf₀ (y : Fin I.n → R) : X.j ∘ f₀ y = f (X.j ∘ y) := funext (hf₀ y)
  have hinc (x : M) : X.inc (X.jM x) = X.j ∘ X.inc₀ x := funext (X.inc_jM x)
  have hemb (x : M) : BP.emb (X.jM x) = X.j ∘ f₀ (X.inc₀ x) := by
    rw [hf₀, ← hinc]
  refine ⟨d, BP, fun x => f₀ (X.inc₀ x), fun x i => congrFun (hemb x) i, ?_, ?_⟩
  · rintro y ⟨m, hm⟩
    -- the element `m` belongs to `M`, since its coordinates are definable over `R`
    have hy : ∀ l, X.j (y l) ∈ X.L₁.dcl X.K (range X.j) := fun l =>
      (X.L₁.dcl X.K).le_closure _ (mem_range_self _)
    have hT := X.isDefinableSetOver_range_inc.mono (empty_subset (range X.j))
    have hf' := hf.mono (empty_subset (range X.j))
    have h : X.L₁.DefinableOver (range X.j) fun b : Fin I.n → X.K =>
        b ∈ range X.inc ∧ f b = fun l => X.j (y l) := by
      fun_prop (disch := first | assumption | exact hy _)
    obtain ⟨b, ⟨m', hm'⟩, hb⟩ := X.j.exists_comp_mem (S := {b | b ∈ range X.inc ∧
      f b = fun l => X.j (y l)}) h ⟨_, ⟨m, rfl⟩, hm⟩
    obtain ⟨x, rfl⟩ := X.mem_of_mem b ⟨m', hm'⟩
    refine ⟨x, funext fun l => X.j.injective ?_⟩
    exact congrFun ((hf₀ _).trans hb) l
  · -- the graph of `f₀` is definable
    have h₁ : X.L₁.IsDefinableSetOver (∅ : Set R) {w : Fin I.n ⊕ Fin d → R |
        X.j ∘ w ∈ {w : Fin I.n ⊕ Fin d → X.K | f (w ∘ Sum.inl) = w ∘ Sum.inr}} := by
      refine X.j.isDefinableSetOver_comp ?_
      rw [image_empty]
      change X.L₁.DefinableOver (∅ : Set X.K) fun w : Fin I.n ⊕ Fin d → X.K =>
        f (fun i => w (.inl i)) = fun i => w (.inr i)
      fun_prop
    have h₂ : L.IsDefinableSetOver (univ : Set R) {w : Fin I.n ⊕ Fin d → R |
        X.j ∘ w ∈ {w : Fin I.n ⊕ Fin d → X.K | f (w ∘ Sum.inl) = w ∘ Sum.inr}} :=
      isDefinableSetOver_iff_definable.2 ((definable_univ_iff X.definable_iff _).1
        ((isDefinableSetOver_iff_definable.1 h₁).mono (empty_subset _)))
    have h₃ := isDefinableSetOver_iff_definable.2 X.definable_inc₀
    have h₄ : L.DefinableOver (univ : Set R) fun z : Fin I.n ⊕ Fin d → R => ∃ b : Fin I.n → R,
        Sum.elim (fun i => z (.inl i)) b ∈ {z : Fin I.n ⊕ Fin I.n → R |
          z ∘ Sum.inl ∈ I.carrier ∧ X.inc₀ (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr} ∧
        Sum.elim b (fun i => z (.inr i)) ∈ {w : Fin I.n ⊕ Fin d → R |
          X.j ∘ w ∈ {w : Fin I.n ⊕ Fin d → X.K | f (w ∘ Sum.inl) = w ∘ Sum.inr}} := by
      fun_prop (disch := assumption)
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₄)
    have key (b : Fin I.n → R) (u : Fin d → R) : f (X.j ∘ b) = X.j ∘ u ↔ f₀ b = u := by
      rw [← hf₀]
      exact X.j.injective.comp_left.eq_iff
    constructor
    · rintro ⟨b, ⟨hz, hb⟩, h⟩
      obtain rfl : X.inc₀ (I.proj (z ∘ Sum.inl)) = b := hb
      exact ⟨hz, (key _ _).1 h⟩
    · rintro ⟨hz, h⟩
      exact ⟨_, ⟨hz, rfl⟩, (key _ _).2 h⟩

end Extension

/-! ### The set-up -/

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- If `M` is not locally modular, then the elements of the big structure `M₁` can be represented by
points of `K ^ d` such that there are interior points, and there is an excellent family of plane
curves in `M₁`. -/
theorem Extension.exists_setup {I : InducedReduct L R L' M} (X : Extension I)
    (hlm : ¬ IsLocallyModular L' M) : ∃ s : Setup I, s.toExtension = X := by
  obtain ⟨d, BP, emb₀, h₁, h₂, h₃⟩ := X.exists_bigPair
  obtain ⟨k, S, C, hS, hC, h₄, h₅, h₆⟩ := not_not.1 hlm
  -- the family is given by formulas without parameters in the language `L₂`
  obtain ⟨φ, rfl⟩ := empty_definable_iff.1 ((X.definable_iff' S).2 hS)
  obtain ⟨ψ, rfl⟩ : ∃ ψ : X.L₂.Formula (Fin k ⊕ Fin 2), C = {v | ψ.Realize v} := by
    have h : L'.DefinableOver (univ : Set M) fun v => v ∈ C := definableOver_iff_definable.2 hC
    have h' : X.L₂.IsDefinableSetOver (∅ : Set M) {w : Fin (k + 2) → M |
        (fun i => w (finSumFinEquiv i)) ∈ C} := by
      refine isDefinableSetOver_iff_definable.2 ((X.definable_iff' _).2
        (isDefinableSetOver_iff_definable.1 ?_))
      exact h.comp (g := fun (w : Fin (k + 2) → M) i => w (finSumFinEquiv i)) (by fun_prop)
    obtain ⟨ψ, hψ⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 h')
    refine ⟨ψ.relabel finSumFinEquiv.symm, Set.ext fun v => ?_⟩
    change v ∈ C ↔ (ψ.relabel finSumFinEquiv.symm).Realize v
    rw [Formula.realize_relabel]
    refine Iff.trans ?_ (Set.ext_iff.1 hψ (v ∘ finSumFinEquiv.symm))
    refine iff_of_eq (congrArg (· ∈ C) (funext fun i => ?_))
    exact congrArg v (finSumFinEquiv.symm_apply_apply i).symm
  have hM := X.jM.elementarilyEquivalent.isStronglyMinimal_iff.2 X.sm
  have hex := exists_excellentFamily_of_formulas X.jM hM
    (fun A hA => BP.acl_ne_univ (hA.mk_lt_aleph0.trans X.big.aleph0_lt)) φ ψ h₄ h₅ h₆
  exact ⟨{ X with
    d := d
    pair := BP
    emb₀ := emb₀
    emb_jM := h₁
    mem_of_emb_mem := h₂
    definable_emb₀ := h₃
    excellent := hex }, rfl⟩

/-- Let `R` be an o-minimal structure on an ordered field in which the order, the addition and the
multiplication are definable, and let `M` be a strongly minimal structure that is a reduct of
a structure interpreted in `R` and is not locally modular. Then there are extensions of `R` and `M`
as in `Setup`. -/
theorem exists_setup [L.IsOMinimal R]
    (hlt : (Set.univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (Set.univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (Set.univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    Nonempty (Setup I) := by
  obtain ⟨X⟩ := exists_extension hlt hadd hmul hM I
  obtain ⟨s, -⟩ := X.exists_setup hlm
  exact ⟨s⟩

end P0010
