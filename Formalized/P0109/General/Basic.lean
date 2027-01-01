module

public import Formalized.Common.DefinableGroup
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable

/-!
# Central extensions of definable groups: the notions

Let `M` be a structure with a linear order. We consider groups `Q` that are definable or, more
generally, interpretable in `M`; they are given by `FirstOrder.Language.InterpGroup`. *Definable*
means definable with parameters.

* `IsDefinableRel`, `IsDefinableHom`: definable relations between two such groups, and definable
  homomorphisms.
* `dim`: the dimension of `Q`. It is the largest `d` such that there is a definable map with finite
  fibres from an open box in `M ^ d` to `Q`. In an o-minimal structure this is the usual dimension.
* `IsTame`: `Q` is the quotient of a definable group by a definable normal subgroup without
  elements of finite order. We only need these interpretable groups.
* `IsDefinablyConnected`: there is no proper definable subgroup of finite index.
* `IsDefinableExt`: an extension `1 → Γ → E → Q → 1` of abstract groups with a definable cocycle.
* `Nice`: every central extension of `Q` by a finite group has a definable cocycle, and all abstract
  subgroups of finite index of definable finite extensions of `Q` are definable. The main theorem
  says that all tame groups have this property. The second part is needed in the proof of the first.
* `HasTrivialRadical`: there is no definable normal solvable subgroup without elements of finite
  order, except the trivial one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
  {Q : Type w} [Group Q] {Q' : Type w} [Group Q'] {Q'' : Type w} [Group Q'']

section Definitions

variable (D : L.InterpGroup M Q) (D' : L.InterpGroup M Q')

/-- A relation between the elements of two groups is definable if the set of all pairs of tuples
that represent related elements is definable. -/
def IsDefinableRel (R : Q → Q' → Prop) : Prop :=
  (univ : Set M).Definable L {z : Fin D.n ⊕ Fin D'.n → M |
    (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D'.carrier) ∧
      R (D.proj (z ∘ Sum.inl)) (D'.proj (z ∘ Sum.inr))}

/-- A homomorphism is definable if its graph is definable. -/
def IsDefinableHom (f : Q →* Q') : Prop := IsDefinableRel D D' fun x y => f x = y

/-- The group is a definable group, or the quotient of a definable group by a definable normal
subgroup without elements of finite order. -/
def IsTame : Prop :=
  ∃ (G : Type w) (_ : Group G) (DG : L.InterpGroup M G) (f : G →* Q), DG.IsDefinableGroup ∧
    Function.Surjective f ∧ IsDefinableHom DG D f ∧ ∀ x ∈ f.ker, IsOfFinOrder x → x = 1

/-- There is no proper definable subgroup of finite index. -/
def IsDefinablyConnected : Prop :=
  ∀ H : Subgroup Q, D.IsDefinable (H : Set Q) → H.FiniteIndex → H = ⊤

/-- There is no definable normal solvable subgroup without elements of finite order, except the
trivial one. -/
def HasTrivialRadical : Prop :=
  ∀ N : Subgroup Q, N.Normal → D.IsDefinable (N : Set Q) → Group.IsSolvable N →
    (∀ x ∈ N, IsOfFinOrder x → x = 1) → N = ⊥

/-- An extension `1 → Γ → E → Q → 1` of abstract groups has a definable cocycle: there is a section
`σ` such that for every `γ ∈ Γ` the relation `σ g * σ h = γ * σ (g * h)` is definable. For a finite
central subgroup `Γ` this means that the extension is equivalent to a definable extension. -/
def IsDefinableExt {Γ E : Type*} [Group Γ] [Group E] (S : GroupExtension Γ E Q) : Prop :=
  ∃ σ : S.Section, σ 1 = 1 ∧
    ∀ γ : Γ, IsDefinableRel D D fun g h => σ g * σ h = S.inl γ * σ (g * h)

/-- Every abstract subgroup of finite index of a definable finite extension of `Q` is definable. -/
def FiniteIndexDefinable : Prop :=
  ∀ (P : Type w) [Group P] (DP : L.InterpGroup M P) (f : P →* Q), Function.Surjective f →
    IsDefinableHom DP D f → Finite f.ker →
      ∀ H : Subgroup P, H.FiniteIndex → DP.IsDefinable (H : Set P)

/-- Every central extension of `Q` by a finite group has a definable cocycle, and every abstract
subgroup of finite index of a definable finite extension of `Q` is definable. -/
structure Nice : Prop where
  isDefinableExt : ∀ (Γ E : Type w) [CommGroup Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E Q),
    S.inl.range ≤ Subgroup.center E → IsDefinableExt D S
  finiteIndexDefinable : FiniteIndexDefinable D

variable [LT M]

/-- The open box in `M ^ d` with the corners `a` and `b`. -/
def box {d : ℕ} (a b : Fin d → M) : Set (Fin d → M) := {x | ∀ i, a i < x i ∧ x i < b i}

/-- The *dimension* of the group: the largest `d` such that there is a definable map with finite
fibres from a nonempty open box in `M ^ d` to the group. -/
noncomputable def dim : ℕ :=
  sSup {d | ∃ (a b : Fin d → M) (f : (Fin d → M) → Q), (∀ i, a i < b i) ∧
    (univ : Set M).Definable L {z : Fin d ⊕ Fin D.n → M |
      (z ∘ Sum.inl ∈ box a b ∧ z ∘ Sum.inr ∈ D.carrier) ∧
        f (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)} ∧
    ∀ q, {x | x ∈ box a b ∧ f x = q}.Finite}

end Definitions

variable {D : L.InterpGroup M Q} {D' : L.InterpGroup M Q'} {D'' : L.InterpGroup M Q''}

theorem IsDefinableRel.swap {R : Q → Q' → Prop} (h : IsDefinableRel D D' R) :
    IsDefinableRel D' D fun x y => R y x := by
  unfold IsDefinableRel at *
  convert h.preimage_comp (Sum.swap : Fin D.n ⊕ Fin D'.n → Fin D'.n ⊕ Fin D.n) using 1
  ext z
  exact and_congr_left' and_comm

/-- The composition of definable relations is definable. -/
theorem IsDefinableRel.comp {R : Q → Q' → Prop} {R' : Q' → Q'' → Prop} (h : IsDefinableRel D D' R)
    (h' : IsDefinableRel D' D'' R') : IsDefinableRel D D'' fun x z => ∃ y, R x y ∧ R' y z := by
  unfold IsDefinableRel at *
  convert Definable.exists_of_finite ((h.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr :
      Fin D.n ⊕ Fin D'.n → (Fin D.n ⊕ Fin D''.n) ⊕ Fin D'.n)).inter
    (h'.preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) :
      Fin D'.n ⊕ Fin D''.n → (Fin D.n ⊕ Fin D''.n) ⊕ Fin D'.n))) using 1
  ext z
  constructor
  · rintro ⟨⟨h₁, h₂⟩, y, h₃, h₄⟩
    obtain ⟨w, hw, rfl⟩ := D'.surjOn (mem_univ y)
    exact ⟨w, ⟨⟨h₁, hw⟩, h₃⟩, ⟨hw, h₂⟩, h₄⟩
  · rintro ⟨w, ⟨⟨h₁, hw⟩, h₃⟩, ⟨-, h₂⟩, h₄⟩
    exact ⟨⟨h₁, h₂⟩, D'.proj w, h₃, h₄⟩

theorem IsDefinableHom.comp {f : Q →* Q'} {g : Q' →* Q''} (hf : IsDefinableHom D D' f)
    (hg : IsDefinableHom D' D'' g) : IsDefinableHom D D'' (g.comp f) := by
  have h := IsDefinableRel.comp hf hg
  unfold IsDefinableHom
  convert h using 3 with x z
  simp

/-- The set of all elements that are related to an element of a definable set is definable. -/
theorem IsDefinableRel.isDefinable_exists {R : Q → Q' → Prop} (h : IsDefinableRel D D' R)
    {S : Set Q'} (hS : D'.IsDefinable S) : D.IsDefinable {x | ∃ y ∈ S, R x y} := by
  unfold IsDefinableRel at h
  unfold InterpGroup.IsDefinable at *
  convert Definable.exists_of_finite (h.inter (hS.preimage_comp Sum.inr)) using 1
  ext x
  constructor
  · rintro ⟨hx, y, hy, h₁⟩
    obtain ⟨w, hw, rfl⟩ := D'.surjOn (mem_univ y)
    exact ⟨w, ⟨⟨hx, hw⟩, h₁⟩, hw, hy⟩
  · rintro ⟨w, ⟨⟨hx, -⟩, h₁⟩, -, hy⟩
    exact ⟨hx, D'.proj w, hy, h₁⟩

/-- The preimage of a definable set under a definable homomorphism is definable. -/
theorem IsDefinableHom.preimage {f : Q →* Q'} (hf : IsDefinableHom D D' f) {S : Set Q'}
    (hS : D'.IsDefinable S) : D.IsDefinable (f ⁻¹' S) := by
  convert IsDefinableRel.isDefinable_exists hf hS using 1
  ext x
  simp

theorem isDefinable_univ : D.IsDefinable univ := by
  unfold InterpGroup.IsDefinable
  convert D.definable_carrier using 1
  ext x
  simp

theorem isDefinableHom_id : IsDefinableHom D D (MonoidHom.id Q) := D.definable_eq

theorem isDefinable_singleton_one : D.IsDefinable {1} := by
  unfold InterpGroup.IsDefinable
  convert D.definable_mul.preimage_comp
    (Sum.elim (Sum.elim id id) id : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → Fin D.n) using 1
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, hx, hx⟩, ?_⟩
    change D.proj x * D.proj x = D.proj x
    rw [mem_singleton_iff.1 h, one_mul]
  · rintro ⟨⟨hx, -, -⟩, h⟩
    exact ⟨hx, mul_eq_left.1 h⟩

theorem isDefinable_singleton (g : Q) : D.IsDefinable {g} := by
  convert (isDefinable_singleton_one (D := D)).preimage_mul_left g⁻¹ using 1
  ext x
  simp [eq_comm]

theorem IsDefinableHom.ker {f : Q →* Q'} (hf : IsDefinableHom D D' f) :
    D.IsDefinable (f.ker : Set Q) :=
  hf.preimage isDefinable_singleton_one

/-! ### Subgroups and quotients -/

section Subgroup

variable {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q))

theorem isDefinableHom_subtype : IsDefinableHom (D.subgroup H hH) D H.subtype := by
  unfold IsDefinableHom IsDefinableRel
  refine (congrArg _ (Set.ext fun z => ?_)).mp
    (D.definable_eq.inter (Definable.preimage_comp Sum.inl hH))
  constructor
  · rintro ⟨⟨⟨h₁, h₃⟩, h⟩, -, h₂⟩
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, (InterpGroup.coe_proj_subgroup hH h₂).trans h⟩
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h⟩
    exact ⟨⟨⟨h₁, h₃⟩, (InterpGroup.coe_proj_subgroup hH h₂).symm.trans h⟩, h₁, h₂⟩

theorem isDefinableHom_mk [H.Normal] :
    IsDefinableHom D (D.quotient H hH) (QuotientGroup.mk' H) :=
  InterpGroup.definable_coset hH

/-- The restriction of a definable homomorphism to the preimage of a definable subgroup. -/
theorem IsDefinableHom.subgroupComap {f : Q' →* Q} (hf : IsDefinableHom D' D f) :
    IsDefinableHom (D'.subgroup (H.comap f) (hf.preimage hH)) (D.subgroup H hH)
      (f.subgroupComap H) := by
  have h₀ : IsDefinableRel D' D fun x y => f x = y := hf
  unfold IsDefinableRel at h₀
  unfold IsDefinableHom IsDefinableRel
  refine (congrArg _ (Set.ext fun z => ?_)).mp (h₀.inter (Definable.preimage_comp Sum.inr hH))
  constructor
  · rintro ⟨⟨⟨h₁, h₃⟩, h⟩, -, h₄⟩
    have h₂ : D'.proj (z ∘ Sum.inl) ∈ H.comap f := by
      rw [Subgroup.mem_comap, show f (D'.proj (z ∘ Sum.inl)) = _ from h]
      exact h₄
    exact ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, Subtype.ext
      ((congrArg f (InterpGroup.coe_proj_subgroup (hf.preimage hH) h₂)).trans
        (h.trans (InterpGroup.coe_proj_subgroup hH h₄).symm))⟩
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩
    exact ⟨⟨⟨h₁, h₃⟩, (congrArg f (InterpGroup.coe_proj_subgroup (hf.preimage hH) h₂)).symm.trans
      ((congrArg Subtype.val h).trans (InterpGroup.coe_proj_subgroup hH h₄))⟩, h₃, h₄⟩

theorem isDefinableGroup_subgroup (hD : D.IsDefinableGroup) :
    (D.subgroup H hH).IsDefinableGroup := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ h
  refine hD hx hy ?_
  rw [← InterpGroup.coe_proj_subgroup hH hx', h, InterpGroup.coe_proj_subgroup hH hy']

/-- Definable subgroups of tame groups are tame. -/
theorem IsTame.subgroup (hD : IsTame D) : IsTame (D.subgroup H hH) := by
  obtain ⟨G, _, DG, f, hG, hf, hfD, hker⟩ := hD
  refine ⟨H.comap f, inferInstance, DG.subgroup (H.comap f) (hfD.preimage hH), f.subgroupComap H,
    isDefinableGroup_subgroup _ hG, ?_, hfD.subgroupComap hH, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  · rintro ⟨x, hx⟩ hx' hfin
    refine Subtype.ext (hker x ?_ (Submonoid.isOfFinOrder_coe.2 hfin))
    exact congrArg Subtype.val hx'

/-- The quotient of a tame group by a definable normal subgroup without elements of finite order is
tame. -/
theorem IsTame.quotient [H.Normal] (hD : IsTame D) (hH' : ∀ x ∈ H, IsOfFinOrder x → x = 1) :
    IsTame (D.quotient H hH) := by
  obtain ⟨G, _, DG, f, hG, hf, hfD, hker⟩ := hD
  refine ⟨G, inferInstance, DG, (QuotientGroup.mk' H).comp f, hG,
    (QuotientGroup.mk'_surjective H).comp hf, hfD.comp (isDefinableHom_mk hH), fun x hx hfin => ?_⟩
  have h : f x ∈ H := (QuotientGroup.eq_one_iff _).1 hx
  exact hker x (hH' _ h (f.isOfFinOrder hfin)) hfin

/-- Quotients of definably connected groups are definably connected. -/
theorem IsDefinablyConnected.quotient [H.Normal] (hD : IsDefinablyConnected D) :
    IsDefinablyConnected (D.quotient H hH) := by
  intro P hP hfin
  have h := hD (P.comap (QuotientGroup.mk' H)) hP inferInstance
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H x
  exact Subgroup.mem_comap.1 (h ▸ Subgroup.mem_top y)

end Subgroup

/-- A definable group is tame. -/
theorem isTame_of_isDefinableGroup (hD : D.IsDefinableGroup) : IsTame D :=
  ⟨Q, inferInstance, D, MonoidHom.id Q, hD, Function.surjective_id, isDefinableHom_id,
    fun _ hx _ => hx⟩

end P0109.General
