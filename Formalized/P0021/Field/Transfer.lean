module

public import Formalized.P0021.Field.RingGraph
public import Mathlib.ModelTheory.ElementaryMaps
import Formalized.Common.ElementaryDefinable

/-!
# The interpreted field in an elementary substructure

Let `K₁` be a structure, for example a valued field, and let `K₀` be an elementary substructure. Let
`M₀` and `M₁` be structures that are interpreted in `K₀` and in `K₁` by the same formulas over `K₀`.
Suppose that a ring `T₁`, for example the field `K₁` or its residue field, is interpretable in `M₁`
such that the map from the representatives to `T₁` is definable in `K₁`. We prove that the
corresponding ring `T₀` for `K₀` is interpretable in `M₀`, by a map that is definable in `K₀`
(`P0021.exists_interpRing_transfer`).

We say only which tuples represent an element of `M₀`, `M₁`, `T₀` or `T₁`, and assume that these
relations are compatible with the embeddings (`P0021.IsCompatible`). So the theorem can be used for
structures whose elements are points of `K₀ ^ n` and of `K₁ ^ n`
(`P0021.exists_interpRing_of_elementary_points`), and also for quotients.

*Proof.* The equality, the addition and the multiplication of the interpreted ring are members of
families of relations that are definable without parameters in `M₁`, and the graph of the map to
`T₁` is a member of a family that is definable without parameters in `K₁`. The condition on the
parameters that these relations fit together (`P0021.IsRepGraph`, `P0021.IsIsomorphism`) is
definable in `K₁` over `K₀`, if we represent the parameters in `M₁` by points. So there are such
parameters in `K₀`, and then the restrictions of the relations to `M₀` and `K₀` fit together as
well, because a nonempty set that is definable over `K₀` has a point in `K₀`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v u' v' w w₁ w' w₁'

namespace P0021

/-! ### Representations -/

/-- Let `j : K₀ → K₁` and `f : X₀ → X₁` be maps, and let the elements of `X₀` and of `X₁` be
represented by tuples of elements of `K₀` and of `K₁`. An element may have several representatives,
but every tuple represents at most one element. The representations are *compatible* if `f` and `j`
preserve the relation that `z` represents `x`, and if a tuple from `K₀` that represents an element
of `X₁` represents an element of `X₀`. -/
structure IsCompatible {X₀ X₁ K₀ K₁ κ : Type*} (j : K₀ → K₁) (f : X₀ → X₁)
    (rep₀ : X₀ → (κ → K₀) → Prop) (rep₁ : X₁ → (κ → K₁) → Prop) : Prop where
  unique : ∀ x y z, rep₁ x z → rep₁ y z → x = y
  exists_rep₀ : ∀ x, ∃ z, rep₀ x z
  exists_rep₁ : ∀ x, ∃ z, rep₁ x z
  map : ∀ x z, rep₀ x z → rep₁ (f x) (j ∘ z)
  exists_of_comp : ∀ x z, rep₁ x (j ∘ z) → ∃ x₀, rep₀ x₀ z

/-- The relation `G` between `X` and `Y` is the graph of a map from a subset of `X` onto a ring,
where the elements of the ring are represented by elements of `Y`. The relations `Q`, `S` and `R`
on `Y` say that two elements represent the same element of the ring, or that the third one
represents the sum or the product. The relations `E`, `A` and `P` on `X` are the corresponding
relations. -/
structure IsRepGraph {X Y : Type*} (Q : Y → Y → Prop) (S R : Y → Y → Y → Prop) (E : X → X → Prop)
    (A P : X → X → X → Prop) (G : X → Y → Prop) : Prop where
  unique : ∀ x a a', G x a → G x a' → Q a a'
  surj : ∀ a, Q a a → ∃ x, G x a
  eq_iff : ∀ x y, E x y ↔ ∃ a, G x a ∧ G y a
  add_iff : ∀ x y z, A x y z ↔ ∃ a a' a'', (G x a ∧ G y a' ∧ G z a'') ∧ S a a' a''
  mul_iff : ∀ x y z, P x y z ↔ ∃ a a' a'', (G x a ∧ G y a' ∧ G z a'') ∧ R a a' a''

theorem isRepGraph_iff {X Y : Type*} {Q : Y → Y → Prop} {S R : Y → Y → Y → Prop}
    {E : X → X → Prop} {A P : X → X → X → Prop} {G : X → Y → Prop} : IsRepGraph Q S R E A P G ↔
      ((∀ x a a', G x a → G x a' → Q a a') ∧ (∀ a, Q a a → ∃ x, G x a) ∧
        ∀ x y, E x y ↔ ∃ a, G x a ∧ G y a) ∧
      (∀ x y z, A x y z ↔ ∃ a a' a'', (G x a ∧ G y a' ∧ G z a'') ∧ S a a' a'') ∧
        ∀ x y z, P x y z ↔ ∃ a a' a'', (G x a ∧ G y a' ∧ G z a'') ∧ R a a' a'' :=
  ⟨fun h => ⟨⟨h.1, h.2, h.3⟩, h.4, h.5⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩⟩

theorem IsRepGraph.congr {X Y : Type*} {Q : Y → Y → Prop} {S R : Y → Y → Y → Prop}
    {E E' : X → X → Prop} {A A' P P' : X → X → X → Prop} {G G' : X → Y → Prop}
    (h : IsRepGraph Q S R E A P G) (hE : ∀ x y, E' x y ↔ E x y) (hA : ∀ x y z, A' x y z ↔ A x y z)
    (hP : ∀ x y z, P' x y z ↔ P x y z) (hG : ∀ x t, G' x t ↔ G x t) :
    IsRepGraph Q S R E' A' P' G' := by
  obtain rfl : E' = E := funext₂ fun x y => propext (hE x y)
  obtain rfl : A' = A := funext₃ fun x y z => propext (hA x y z)
  obtain rfl : P' = P := funext₃ fun x y z => propext (hP x y z)
  obtain rfl : G' = G := funext₂ fun x t => propext (hG x t)
  exact h

/-- The relations of an interpreted ring, if the elements of the structure and the elements of the
ring are represented by tuples. -/
theorem isRepGraph_of_interpRing {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]
    {T : Type w} [Ring T] (D : Trichotomy.InterpRing L' M T) {V Y : Type*} {rep : M → V → Prop}
    (hrep : ∀ m m' z, rep m z → rep m' z → m = m') (hrep' : ∀ m, ∃ z, rep m z)
    {τ : T → Y → Prop} (hτ : ∀ t t' a, τ t a → τ t' a → t = t') (hτ' : ∀ t, ∃ a, τ t a) :
    IsRepGraph (fun a a' => ∃ t, τ t a ∧ τ t a')
      (fun a a' a'' => ∃ t t', (τ t a ∧ τ t' a') ∧ τ (t + t') a'')
      (fun a a' a'' => ∃ t t', (τ t a ∧ τ t' a') ∧ τ (t * t') a'')
      (fun X Y => ∃ z ∈ {z : Fin D.n ⊕ Fin D.n → M |
        (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
          D.proj (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)}, ∀ i, rep (z i) (Sum.elim X Y i))
      (fun X Y Z => ∃ z ∈ {z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M |
        (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
          z ∘ Sum.inr ∈ D.carrier) ∧
        D.proj (z ∘ Sum.inl ∘ Sum.inl) + D.proj (z ∘ Sum.inl ∘ Sum.inr) = D.proj (z ∘ Sum.inr)},
        ∀ i, rep (z i) (Sum.elim (Sum.elim X Y) Z i))
      (fun X Y Z => ∃ z ∈ {z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M |
        (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
          z ∘ Sum.inr ∈ D.carrier) ∧
        D.proj (z ∘ Sum.inl ∘ Sum.inl) * D.proj (z ∘ Sum.inl ∘ Sum.inr) = D.proj (z ∘ Sum.inr)},
        ∀ i, rep (z i) (Sum.elim (Sum.elim X Y) Z i))
      fun X a => ∃ u ∈ D.carrier, (∀ i, rep (u i) (X i)) ∧ τ (D.proj u) a := by
  have huniq {ι : Type} {u u' : ι → M} {X : ι → V} (h : ∀ i, rep (u i) (X i))
      (h' : ∀ i, rep (u' i) (X i)) : u = u' := funext fun i => hrep _ _ _ (h i) (h' i)
  have hop {op : T → T → T} {S : Set ((Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M)}
      (hS : ∀ z, z ∈ S ↔ (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
        z ∘ Sum.inr ∈ D.carrier) ∧
          op (D.proj (z ∘ Sum.inl ∘ Sum.inl)) (D.proj (z ∘ Sum.inl ∘ Sum.inr)) =
            D.proj (z ∘ Sum.inr)) (X Y Z : Fin D.n → V) :
      (∃ z ∈ S, ∀ i, rep (z i) (Sum.elim (Sum.elim X Y) Z i)) ↔ ∃ a a' a'',
        ((∃ u ∈ D.carrier, (∀ i, rep (u i) (X i)) ∧ τ (D.proj u) a) ∧
          (∃ u ∈ D.carrier, (∀ i, rep (u i) (Y i)) ∧ τ (D.proj u) a') ∧
            ∃ u ∈ D.carrier, (∀ i, rep (u i) (Z i)) ∧ τ (D.proj u) a'') ∧
          ∃ t t', (τ t a ∧ τ t' a') ∧ τ (op t t') a'' := by
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := (hS z).1 hz
      obtain ⟨a, ha⟩ := hτ' (D.proj (z ∘ Sum.inl ∘ Sum.inl))
      obtain ⟨a', ha'⟩ := hτ' (D.proj (z ∘ Sum.inl ∘ Sum.inr))
      obtain ⟨a'', ha''⟩ := hτ' (D.proj (z ∘ Sum.inr))
      exact ⟨a, a', a'', ⟨⟨_, h₁, fun i => h (.inl (.inl i)), ha⟩,
        ⟨_, h₂, fun i => h (.inl (.inr i)), ha'⟩, _, h₃, fun i => h (.inr i), ha''⟩,
        _, _, ⟨ha, ha'⟩, h₄ ▸ ha''⟩
    · rintro ⟨a, a', a'', ⟨⟨x, hx, h₁, h₂⟩, ⟨y, hy, h₃, h₄⟩, z, hz, h₅, h₆⟩, t, t', ⟨h₇, h₈⟩, h₉⟩
      obtain rfl := hτ _ _ _ h₂ h₇
      obtain rfl := hτ _ _ _ h₄ h₈
      exact ⟨Sum.elim (Sum.elim x y) z, (hS _).2 ⟨⟨hx, hy, hz⟩, hτ _ _ _ h₉ h₆⟩,
        Sum.rec (Sum.rec h₁ h₃) h₅⟩
  refine ⟨?_, ?_, fun X Y => ?_, hop fun z => Iff.rfl, hop fun z => Iff.rfl⟩
  · rintro X a a' ⟨u, hu, h₁, h₂⟩ ⟨u', hu', h₃, h₄⟩
    obtain rfl := huniq h₁ h₃
    exact ⟨_, h₂, h₄⟩
  · rintro a ⟨t, ht, -⟩
    obtain ⟨u, hu, rfl⟩ := D.surjOn (mem_univ t)
    choose X hX using fun i => hrep' (u i)
    exact ⟨X, u, hu, hX, ht⟩
  · constructor
    · rintro ⟨z, ⟨⟨h₁, h₂⟩, h₃⟩, h⟩
      obtain ⟨a, ha⟩ := hτ' (D.proj (z ∘ Sum.inl))
      exact ⟨a, ⟨_, h₁, fun i => h (.inl i), ha⟩, _, h₂, fun i => h (.inr i), h₃ ▸ ha⟩
    · rintro ⟨a, ⟨x, hx, h₁, h₂⟩, y, hy, h₃, h₄⟩
      exact ⟨Sum.elim x y, ⟨⟨hx, hy⟩, hτ _ _ _ h₂ h₄⟩, Sum.rec h₁ h₃⟩

/-! ### Relations between points -/

section Points

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {A : Set K} {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] {n : ℕ} {rep : M → (Fin n → K) → Prop}

/-- Suppose that the elements of `M` are represented by points of `K ^ n`, such that the relations
of `M` give definable relations between the representatives. Then the same is true for relations
with an arbitrary finite set of variables. -/
theorem definableOver_rep {B : Set M} (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)),
      L'.IsDefinableSetOver B S → L.IsDefinableSetOver A
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i, rep (x i) fun l => z (i, l)})
    {α : Type} [Finite α] {S : Set (α → M)} (hS : L'.IsDefinableSetOver B S) :
    L.DefinableOver A fun z : α → Fin n → K => ∃ x ∈ S, ∀ i, rep (x i) (z i) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h := hdef k {x | (fun a => x (e a)) ∈ S}
    (DefinableOver.comp hS (g := fun (x : Fin k → M) a => x (e a)) (by fun_prop))
  refine (congrArg _ (funext fun z => propext ?_)).mp (DefinableOver.comp h
    (g := fun (z : α → Fin n → K) (p : Fin k × Fin n) => z (e.symm p.1) p.2) (by fun_prop))
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨_, hx, fun a => by simpa using h (e a)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨fun i => x (e.symm i), by simpa using hx, fun i => h _⟩

/-- Let `Φ` be a family of sets of tuples of elements of `M`. The condition on two tuples `C` and
`Z` of points that they represent tuples `w` and `z` of elements of `M` such that `z` belongs to the
member of the family with the parameters `w (e i)`. -/
def PointRel (rep : M → (Fin n → K) → Prop) {γ β : Type} {s : ℕ}
    (Φ : (Fin s → M) → Set (β → M)) (e : Fin s → γ) (C : γ → Fin n → K) (Z : β → Fin n → K) :
    Prop :=
  ∃ q ∈ {q : γ ⊕ β → M | (fun i => q (.inr i)) ∈ Φ fun i => q (.inl (e i))},
    ∀ i, rep (q i) (Sum.elim C Z i)

theorem definableOver_pointRel (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)),
      L'.IsDefinableSetOver (∅ : Set M) S → L.IsDefinableSetOver A
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i, rep (x i) fun l => z (i, l)})
    {γ β : Type} [Finite γ] [Finite β] {s : ℕ} {Φ : (Fin s → M) → Set (β → M)}
    (hΦ : L'.DefinableOver (∅ : Set M) Φ) (e : Fin s → γ) : L.DefinableOver A
      fun p : (γ → Fin n → K) × (β → Fin n → K) => PointRel rep Φ e p.1 p.2 := by
  have h : L'.IsDefinableSetOver (∅ : Set M)
      {q : γ ⊕ β → M | (fun i => q (.inr i)) ∈ Φ fun i => q (.inl (e i))} :=
    DefinableOver.mem (E := fun q : γ ⊕ β → M => Φ fun i => q (.inl (e i)))
      (f := fun q i => q (.inr i)) (hΦ.comp (by fun_prop)) (by fun_prop)
  exact (definableOver_rep hdef h).comp
    (g := fun p : (γ → Fin n → K) × (β → Fin n → K) => Sum.elim p.1 p.2) (by fun_prop)

omit [L.Structure K] [L'.Structure M] in
theorem pointRel_iff (hrep : ∀ m m' z, rep m z → rep m' z → m = m') {γ β : Type} {s : ℕ}
    {Φ : (Fin s → M) → Set (β → M)} {e : Fin s → γ} {w : γ → M} {C : γ → Fin n → K}
    (hC : ∀ i, rep (w i) (C i)) {Z : β → Fin n → K} :
    PointRel rep Φ e C Z ↔ ∃ z ∈ Φ fun i => w (e i), ∀ i, rep (z i) (Z i) := by
  constructor
  · rintro ⟨q, hq, h⟩
    have h₁ : (fun i => q (.inl i)) = w := funext fun i => hrep _ _ _ (h (.inl i)) (hC i)
    refine ⟨fun i => q (.inr i), ?_, fun i => h (.inr i)⟩
    rw [← h₁]
    exact hq
  · rintro ⟨z, hz, h⟩
    exact ⟨Sum.elim w z, hz, Sum.rec hC h⟩

omit [L.Structure K] [L'.Structure M] in
theorem pointRel_iff_mem (hrep : ∀ m m' z, rep m z → rep m' z → m = m') {γ β : Type} {s : ℕ}
    {Φ : (Fin s → M) → Set (β → M)} {e : Fin s → γ} {w : γ → M} {C : γ → Fin n → K}
    (hC : ∀ i, rep (w i) (C i)) {z : β → M} {Z : β → Fin n → K} (hZ : ∀ i, rep (z i) (Z i)) :
    PointRel rep Φ e C Z ↔ z ∈ Φ fun i => w (e i) := by
  refine (pointRel_iff hrep hC).trans ⟨fun ⟨z', hz', h⟩ => ?_, fun h => ⟨z, h, hZ⟩⟩
  obtain rfl : z' = z := funext fun i => hrep _ _ _ (h i) (hZ i)
  exact hz'

omit [L'.Structure M] in
/-- For definable families of relations it is a definable condition that they have these
properties. -/
theorem definableOver_isRepGraph {X : Type*} [PlotSpace L K X] {N m : ℕ}
    {Q : X → Set ((Fin m → K) × (Fin m → K))}
    {S R : X → Set (((Fin m → K) × (Fin m → K)) × (Fin m → K))}
    {E : X → Set (Fin N ⊕ Fin N → Fin n → K)} {A' P : X → Set ((Fin N ⊕ Fin N) ⊕ Fin N → Fin n → K)}
    {G : X → Set ((Fin N → Fin n → K) × (Fin m → K))} (hQ : L.DefinableOver A Q)
    (hS : L.DefinableOver A S) (hR : L.DefinableOver A R) (hE : L.DefinableOver A E)
    (hA : L.DefinableOver A A') (hP : L.DefinableOver A P) (hG : L.DefinableOver A G) :
    L.DefinableOver A fun x => IsRepGraph (fun a a' => (a, a') ∈ Q x)
      (fun a a' a'' => ((a, a'), a'') ∈ S x) (fun a a' a'' => ((a, a'), a'') ∈ R x)
      (fun X Y => Sum.elim X Y ∈ E x) (fun X Y Z => Sum.elim (Sum.elim X Y) Z ∈ A' x)
      (fun X Y Z => Sum.elim (Sum.elim X Y) Z ∈ P x) fun X a => (X, a) ∈ G x := by
  simp only [isRepGraph_iff]
  fun_prop

/-- The points `C` represent parameters in `M`, the relation `G` is the graph of a map from tuples
of elements of `M` to a ring, and the members of the families `E`, `A` and `P` with these parameters
correspond to the equality, the addition and the multiplication of the ring. The relations `Q`, `S`
and `R` are those of `P0021.IsRepGraph`. -/
def IsIsomorphism {m : ℕ} (rep : M → (Fin n → K) → Prop) (Q : (Fin m → K) → (Fin m → K) → Prop)
    (S R : (Fin m → K) → (Fin m → K) → (Fin m → K) → Prop) {N s₁ s₂ s₃ : ℕ}
    (E : (Fin s₁ → M) → Set (Fin N ⊕ Fin N → M))
    (A : (Fin s₂ → M) → Set ((Fin N ⊕ Fin N) ⊕ Fin N → M))
    (P : (Fin s₃ → M) → Set ((Fin N ⊕ Fin N) ⊕ Fin N → M))
    (C : Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃) → Fin n → K) (G : Set ((Fin N → Fin n → K) × (Fin m → K))) :
    Prop :=
  ((∀ i, ∃ m, rep m (C i)) ∧ (∀ X a, (X, a) ∈ G → ∀ i, ∃ m, rep m (X i)) ∧
    ∀ X a, (X, a) ∈ G → ∀ X' a', (∀ i, ∃ m, rep m (X i) ∧ rep m (X' i)) → Q a a' → (X', a') ∈ G) ∧
    IsRepGraph Q S R (fun X Y => Sum.elim X Y ∈ {Z | PointRel rep E Sum.inl C Z})
      (fun X Y Z => Sum.elim (Sum.elim X Y) Z ∈ {Z | PointRel rep A (Sum.inr ∘ Sum.inl) C Z})
      (fun X Y Z => Sum.elim (Sum.elim X Y) Z ∈ {Z | PointRel rep P (Sum.inr ∘ Sum.inr) C Z})
      fun X a => (X, a) ∈ G

theorem definableOver_isIsomorphism (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)),
      L'.IsDefinableSetOver (∅ : Set M) S → L.IsDefinableSetOver A
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i, rep (x i) fun l => z (i, l)}) {m : ℕ}
    {Q : (Fin m → K) → (Fin m → K) → Prop} {S R : (Fin m → K) → (Fin m → K) → (Fin m → K) → Prop}
    (hQ : L.DefinableOver A fun q : (Fin m → K) × (Fin m → K) => Q q.1 q.2)
    (hS : L.DefinableOver A fun q : ((Fin m → K) × (Fin m → K)) × (Fin m → K) => S q.1.1 q.1.2 q.2)
    (hR : L.DefinableOver A fun q : ((Fin m → K) × (Fin m → K)) × (Fin m → K) => R q.1.1 q.1.2 q.2)
    {N s₁ s₂ s₃ : ℕ} {E : (Fin s₁ → M) → Set (Fin N ⊕ Fin N → M)}
    {A' : (Fin s₂ → M) → Set ((Fin N ⊕ Fin N) ⊕ Fin N → M)}
    {P : (Fin s₃ → M) → Set ((Fin N ⊕ Fin N) ⊕ Fin N → M)}
    (hE : L'.DefinableOver (∅ : Set M) E) (hA : L'.DefinableOver (∅ : Set M) A')
    (hP : L'.DefinableOver (∅ : Set M) P) {X : Type*} [PlotSpace L K X]
    {C : X → Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃) → Fin n → K}
    {G : X → Set ((Fin N → Fin n → K) × (Fin m → K))} (hC : L.DefinableOver A C)
    (hG : L.DefinableOver A G) :
    L.DefinableOver A fun x => IsIsomorphism rep Q S R E A' P (C x) (G x) := by
  have hran : L.DefinableOver A fun y : Fin n → K => ∃ m, rep m y := by
    have h := definableOver_rep (α := Fin 1) (S := univ) hdef (.const_prop True)
    refine (congrArg _ (funext fun y => propext ?_)).mp (h.comp
      (g := fun (y : Fin n → K) (_ : Fin 1) => y) (by fun_prop))
    exact ⟨fun ⟨x, _, hx⟩ => ⟨x 0, hx 0⟩, fun ⟨m, hm⟩ => ⟨fun _ => m, mem_univ _, fun _ => hm⟩⟩
  have hsame : L.DefinableOver A fun y : (Fin n → K) × (Fin n → K) =>
      ∃ m, rep m y.1 ∧ rep m y.2 := by
    have h := definableOver_rep (α := Fin 2) (S := {v | v 0 = v 1}) hdef (by
      change L'.DefinableOver (∅ : Set M) fun v : Fin 2 → M => v 0 = v 1
      fun_prop)
    refine (congrArg _ (funext fun y => propext ?_)).mp (h.comp
      (g := fun y : (Fin n → K) × (Fin n → K) => ![y.1, y.2]) (by fun_prop))
    constructor
    · rintro ⟨x, hx, h⟩
      have hx : x 0 = x 1 := hx
      exact ⟨x 0, h 0, hx ▸ h 1⟩
    · rintro ⟨m, h₁, h₂⟩
      exact ⟨fun _ => m, rfl, Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩
  refine .and (.and (.forall_finite fun i => hran.comp (g := fun x => C x i) (by fun_prop))
    (.and ?_ ?_)) ?_
  · exact definableOver_forall_points (.forall_tuple (.imp (by fun_prop) (.forall_finite fun i =>
      hran.comp (g := fun p : (X × (Fin N → Fin n → K)) × (Fin m → K) => p.1.2 i) (by fun_prop))))
  · refine definableOver_forall_points (.forall_tuple (.imp (by fun_prop)
      (definableOver_forall_points (.forall_tuple (.imp (.forall_finite fun i => ?_)
        (.imp ?_ (by fun_prop)))))))
    · exact hsame.comp (g := fun p : (((X × (Fin N → Fin n → K)) × (Fin m → K)) ×
        (Fin N → Fin n → K)) × (Fin m → K) => (p.1.1.1.2 i, p.1.2 i)) (by fun_prop)
    · exact hQ.comp (g := fun p : (((X × (Fin N → Fin n → K)) × (Fin m → K)) ×
        (Fin N → Fin n → K)) × (Fin m → K) => (p.1.1.2, p.2)) (by fun_prop)
  · exact definableOver_isRepGraph (Q := fun _ => {q | Q q.1 q.2})
      (S := fun _ => {q | S q.1.1 q.1.2 q.2}) (R := fun _ => {q | R q.1.1 q.1.2 q.2})
      (.const_set hQ) (.const_set hS) (.const_set hR)
      (.ofPred ((definableOver_pointRel hdef hE _).comp (.prodMk (hC.comp .fst) .snd)))
      (.ofPred ((definableOver_pointRel hdef hA _).comp (.prodMk (hC.comp .fst) .snd)))
      (.ofPred ((definableOver_pointRel hdef hP _).comp (.prodMk (hC.comp .fst) .snd))) hG

end Points

/-! ### The transfer -/

section Transfer

variable {L : Language.{u, v}} {K₀ : Type w} {K₁ : Type w₁} [L.Structure K₀] [L.Structure K₁]
  (j : K₀ ↪ₑ[L] K₁) {L' : Language.{u', v'}} {M₀ : Type w'} {M₁ : Type w₁'} [L'.Structure M₀]
  [L'.Structure M₁] {n m : ℕ} {T₀ T₁ : Type*} [Ring T₀] [Ring T₁]

/-- **The transfer.** Let `j : K₀ → K₁` be an elementary embedding, and let `jM : M₀ → M₁` be an
elementary embedding of structures whose elements are represented by points of `K₀ ^ n` and of
`K₁ ^ n`. Let `f : T₀ → T₁` be an injective homomorphism of rings whose elements are represented by
points of `K₀ ^ m` and of `K₁ ^ m`. Suppose that the representations are compatible with the
embeddings, and that the relations of `M₁` and the operations of `T₁` give relations between the
representatives that are definable in `K₁` over the image of `K₀`. If the ring `T₁` is interpretable
in `M₁` by a map that is definable in `K₁`, then the ring `T₀` is interpretable in `M₀` by a map
that is definable in `K₀`. -/
theorem exists_interpRing_transfer (jM : M₀ ↪ₑ[L'] M₁) {rep₀ : M₀ → (Fin n → K₀) → Prop}
    {rep₁ : M₁ → (Fin n → K₁) → Prop} (hrep : IsCompatible j jM rep₀ rep₁)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M₁)), L'.IsDefinableSetOver (∅ : Set M₁) S →
      L.IsDefinableSetOver (range j)
        {z : Fin k × Fin n → K₁ | ∃ x ∈ S, ∀ i, rep₁ (x i) fun l => z (i, l)})
    {f : T₀ →+* T₁} (hf : Function.Injective f) {τ₀ : T₀ → (Fin m → K₀) → Prop}
    {τ₁ : T₁ → (Fin m → K₁) → Prop} (hτ : IsCompatible j f τ₀ τ₁)
    (hQ : L.DefinableOver (range j) fun q : (Fin m → K₁) × (Fin m → K₁) =>
      ∃ t, τ₁ t q.1 ∧ τ₁ t q.2)
    (hS : L.DefinableOver (range j) fun q : ((Fin m → K₁) × (Fin m → K₁)) × (Fin m → K₁) =>
      ∃ t t', (τ₁ t q.1.1 ∧ τ₁ t' q.1.2) ∧ τ₁ (t + t') q.2)
    (hR : L.DefinableOver (range j) fun q : ((Fin m → K₁) × (Fin m → K₁)) × (Fin m → K₁) =>
      ∃ t t', (τ₁ t q.1.1 ∧ τ₁ t' q.1.2) ∧ τ₁ (t * t') q.2)
    (D₁ : Trichotomy.InterpRing L' M₁ T₁) (hD₁ : L.DefinableOver (univ : Set K₁)
      fun q : (Fin D₁.n → Fin n → K₁) × (Fin m → K₁) =>
        ∃ u ∈ D₁.carrier, (∀ i, rep₁ (u i) (q.1 i)) ∧ τ₁ (D₁.proj u) q.2) :
    ∃ D₀ : Trichotomy.InterpRing L' M₀ T₀, L.DefinableOver (univ : Set K₀)
      fun q : (Fin D₀.n → Fin n → K₀) × (Fin m → K₀) =>
        ∃ u ∈ D₀.carrier, (∀ i, rep₀ (u i) (q.1 i)) ∧ τ₀ (D₀.proj u) q.2 := by
  -- the relations are members of families that are definable without parameters
  obtain ⟨s₁, c₁, E, -, hE, hEc⟩ :=
    (isDefinableSetOver_iff_definable.2 D₁.definable_eq).exists_family
  obtain ⟨s₂, c₂, A, -, hA, hAc⟩ :=
    (isDefinableSetOver_iff_definable.2 D₁.definable_add).exists_family
  obtain ⟨s₃, c₃, P, -, hP, hPc⟩ :=
    (isDefinableSetOver_iff_definable.2 D₁.definable_mul).exists_family
  have hgr : L.IsDefinableSetOver (univ : Set K₁) {z : (Fin D₁.n × Fin n) ⊕ Fin m → K₁ |
      ∃ u ∈ D₁.carrier, (∀ i, rep₁ (u i) fun l => z (.inl (i, l))) ∧
        τ₁ (D₁.proj u) fun l => z (.inr l)} :=
    hD₁.comp (g := fun z : (Fin D₁.n × Fin n) ⊕ Fin m → K₁ =>
      (fun i l => z (.inl (i, l)), fun l => z (.inr l))) (by fun_prop)
  obtain ⟨r, d, G, -, hG, hGd⟩ := hgr.exists_family
  let pt (q : (Fin D₁.n → Fin n → K₁) × (Fin m → K₁)) : (Fin D₁.n × Fin n) ⊕ Fin m → K₁ :=
    Sum.elim (fun p => q.1 p.1 p.2) q.2
  -- the conditions on the parameters
  have hgood : L.IsDefinableSetOver (range j)
      {c : ((Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃)) × Fin n) ⊕ Fin r → K₁ |
        IsIsomorphism rep₁ (fun a a' => ∃ t, τ₁ t a ∧ τ₁ t a')
          (fun a a' a'' => ∃ t t', (τ₁ t a ∧ τ₁ t' a') ∧ τ₁ (t + t') a'')
          (fun a a' a'' => ∃ t t', (τ₁ t a ∧ τ₁ t' a') ∧ τ₁ (t * t') a'') E A P
          (fun i l => c (.inl (i, l))) {q | pt q ∈ G fun i => c (.inr i)}} := by
    refine definableOver_isIsomorphism hdef hQ hS hR hE hA hP (by fun_prop) (.ofPred (.mem ?_ ?_))
    · exact (hG.mono (empty_subset _)).comp (by fun_prop)
    · fun_prop
  -- they can be satisfied in `K₁`
  choose ρ₁ hρ₁ using hrep.exists_rep₁
  have hex : IsIsomorphism rep₁ (fun a a' => ∃ t, τ₁ t a ∧ τ₁ t a')
      (fun a a' a'' => ∃ t t', (τ₁ t a ∧ τ₁ t' a') ∧ τ₁ (t + t') a'')
      (fun a a' a'' => ∃ t t', (τ₁ t a ∧ τ₁ t' a') ∧ τ₁ (t * t') a'') E A P
      (fun i => ρ₁ (Sum.elim c₁ (Sum.elim c₂ c₃) i)) {q | pt q ∈ G d} := by
    have hmem (X : Fin D₁.n → Fin n → K₁) (a : Fin m → K₁) : pt (X, a) ∈ G d ↔
        ∃ u ∈ D₁.carrier, (∀ i, rep₁ (u i) (X i)) ∧ τ₁ (D₁.proj u) a := by
      rw [hGd]
      rfl
    refine ⟨⟨fun i => ⟨_, hρ₁ _⟩, fun X a h i => ?_, fun X a h X' a' hX ha => ?_⟩, ?_⟩
    · obtain ⟨u, -, hu, -⟩ := (hmem X a).1 h
      exact ⟨_, hu i⟩
    · obtain ⟨u, hu, hu', ha'⟩ := (hmem X a).1 h
      refine (hmem X' a').2 ⟨u, hu, fun i => ?_, ?_⟩
      · obtain ⟨m, h₁, h₂⟩ := hX i
        exact hrep.unique _ _ _ h₁ (hu' i) ▸ h₂
      · obtain ⟨t, h₁, h₂⟩ := ha
        exact hτ.unique _ _ _ h₁ ha' ▸ h₂
    · refine (isRepGraph_of_interpRing D₁ hrep.unique hrep.exists_rep₁ hτ.unique
        hτ.exists_rep₁).congr (fun X Y => (pointRel_iff hrep.unique fun i => hρ₁ _).trans ?_)
          (fun X Y Z => (pointRel_iff hrep.unique fun i => hρ₁ _).trans ?_)
          (fun X Y Z => (pointRel_iff hrep.unique fun i => hρ₁ _).trans ?_) hmem
      · change (∃ z ∈ E c₁, _) ↔ _
        rw [hEc]
      · change (∃ z ∈ A c₂, _) ↔ _
        rw [hAc]
      · change (∃ z ∈ P c₃, _) ↔ _
        rw [hPc]
  -- so they can be satisfied in `K₀`
  obtain ⟨q, ⟨⟨h₁, h₂, h₃⟩, h₄⟩⟩ := j.exists_comp_mem hgood
    ⟨Sum.elim (fun p => ρ₁ (Sum.elim c₁ (Sum.elim c₂ c₃) p.1) p.2) d, hex⟩
  have hc' (i : Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃)) : ∃ c, rep₀ c fun l => q (.inl (i, l)) := by
    obtain ⟨m, hm⟩ := h₁ i
    exact hrep.exists_of_comp m (fun l => q (.inl (i, l))) hm
  choose c₀ hc₀ using hc'
  have hc (i : Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃)) :
      rep₁ (jM (c₀ i)) fun l => (j ∘ q) (.inl (i, l)) := hrep.map _ _ (hc₀ i)
  let G₁ : Set ((Fin D₁.n → Fin n → K₁) × (Fin m → K₁)) :=
    {q' | pt q' ∈ G fun i => (j ∘ q) (.inr i)}
  have hj (x : K₀) : j x ∈ L.dcl K₁ (range j) := (L.dcl K₁).le_closure _ (mem_range_self _)
  have hG₀ : L.IsDefinableSetOver (range j) (G fun i => (j ∘ q) (.inr i)) :=
    (hG.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i => hj _)
  have hG₁ : L.DefinableOver (range j)
      fun q : (Fin D₁.n → Fin n → K₁) × (Fin m → K₁) => q ∈ G₁ :=
    DefinableOver.comp hG₀ (g := pt) (by fun_prop)
  -- representatives of the elements of `M₀`
  choose ρ hρ using hrep.exists_rep₀
  let X (u : Fin D₁.n → M₀) (i : Fin D₁.n) : Fin n → K₁ := j ∘ ρ (u i)
  have hX (u : Fin D₁.n → M₀) (i : Fin D₁.n) : rep₁ (jM (u i)) (X u i) := hrep.map _ _ (hρ _)
  have hQr {t : T₁} {a : Fin m → K₁} (h : τ₁ t a) : ∃ t, τ₁ t a ∧ τ₁ t a := ⟨t, h, h⟩
  -- the values at tuples of elements of `M₀` have representatives in `K₀`
  let Γ (u : Fin D₁.n → M₀) (t : T₀) : Prop := ∃ a, τ₀ t a ∧ (X u, j ∘ a) ∈ G₁
  have hval {u : Fin D₁.n → M₀} {a : Fin m → K₁} (h : (X u, a) ∈ G₁) : ∃ t, Γ u t := by
    have hd : L.IsDefinableSetOver (range j) {a : Fin m → K₁ | (X u, a) ∈ G₁} :=
      hG₁.comp (g := fun a => (X u, a)) (.prodMk (.pi fun i => .const_tuple fun l => hj _) .id)
    obtain ⟨a, ha⟩ := j.exists_comp_mem hd ⟨a, h⟩
    obtain ⟨t₁, ht₁, -⟩ := h₄.unique _ _ _ ha ha
    obtain ⟨t, ht⟩ := hτ.exists_of_comp _ _ ht₁
    exact ⟨t, a, ht, ha⟩
  have hΓ {u : Fin D₁.n → M₀} {t : T₀} (h : Γ u t) (a : Fin m → K₁) :
      (X u, a) ∈ G₁ ↔ τ₁ (f t) a := by
    obtain ⟨b, hb, h⟩ := h
    have hb' := hτ.map _ _ hb
    constructor
    · intro h'
      obtain ⟨s, h₅, h₆⟩ := h₄.unique _ _ _ h h'
      exact hτ.unique _ _ _ h₅ hb' ▸ h₆
    · intro h'
      exact h₃ _ _ h _ _ (fun i => ⟨_, hX u i, hX u i⟩) ⟨f t, hb', h'⟩
  have hop {op₀ : T₀ → T₀ → T₀} {op₁ : T₁ → T₁ → T₁} (hf' : ∀ t t', f (op₀ t t') = op₁ (f t) (f t'))
      (u u' u'' : Fin D₁.n → M₀) : (∃ a a' a'', ((X u, a) ∈ G₁ ∧ (X u', a') ∈ G₁ ∧
        (X u'', a'') ∈ G₁) ∧ ∃ t t', (τ₁ t a ∧ τ₁ t' a') ∧ τ₁ (op₁ t t') a'') ↔
          ∃ t t', (Γ u t ∧ Γ u' t') ∧ Γ u'' (op₀ t t') := by
    constructor
    · rintro ⟨a, a', a'', ⟨h₅, h₆, h₇⟩, s, s', ⟨h₈, h₉⟩, h₁₀⟩
      obtain ⟨t, ht⟩ := hval h₅
      obtain ⟨t', ht'⟩ := hval h₆
      obtain ⟨t'', ht''⟩ := hval h₇
      obtain rfl := hτ.unique _ _ _ ((hΓ ht a).1 h₅) h₈
      obtain rfl := hτ.unique _ _ _ ((hΓ ht' a').1 h₆) h₉
      have h := hτ.unique _ _ _ ((hΓ ht'' a'').1 h₇) h₁₀
      rw [← hf'] at h
      exact ⟨t, t', ⟨ht, ht'⟩, hf h ▸ ht''⟩
    · rintro ⟨t, t', ⟨ht, ht'⟩, ht''⟩
      obtain ⟨a, ha⟩ := hτ.exists_rep₁ (f t)
      obtain ⟨a', ha'⟩ := hτ.exists_rep₁ (f t')
      obtain ⟨a'', ha''⟩ := hτ.exists_rep₁ (f (op₀ t t'))
      exact ⟨a, a', a'', ⟨(hΓ ht a).2 ha, (hΓ ht' a').2 ha', (hΓ ht'' a'').2 ha''⟩, f t, f t',
        ⟨ha, ha'⟩, hf' t t' ▸ ha''⟩
  have hX₂ (u u' : Fin D₁.n → M₀) (i : Fin D₁.n ⊕ Fin D₁.n) :
      rep₁ (jM (Sum.elim u u' i)) (Sum.elim (X u) (X u') i) := by
    rcases i with i | i <;> exact hX _ i
  have hX₃ (u u' u'' : Fin D₁.n → M₀) (i : (Fin D₁.n ⊕ Fin D₁.n) ⊕ Fin D₁.n) :
      rep₁ (jM (Sum.elim (Sum.elim u u') u'' i)) (Sum.elim (Sum.elim (X u) (X u')) (X u'') i) := by
    rcases i with (i | i) | i <;> exact hX _ i
  have h₅ : IsRingGraph
      (fun u u' => (fun i => jM (Sum.elim u u' i)) ∈ E fun i => jM (c₀ (.inl i)))
      (fun u u' u'' => (fun i => jM (Sum.elim (Sum.elim u u') u'' i)) ∈
        A fun i => jM (c₀ (.inr (.inl i))))
      (fun u u' u'' => (fun i => jM (Sum.elim (Sum.elim u u') u'' i)) ∈
        P fun i => jM (c₀ (.inr (.inr i)))) Γ := by
    refine ⟨fun u t t' h h' => ?_, fun t => ?_, fun u u' => ?_, fun u u' u'' => ?_,
      fun u u' u'' => ?_⟩
    · obtain ⟨a, ha, h₆⟩ := h'
      exact hf (hτ.unique _ _ _ ((hΓ h _).1 h₆) (hτ.map _ _ ha))
    · obtain ⟨a, ha⟩ := hτ.exists_rep₀ t
      obtain ⟨Y, hY⟩ := h₄.surj (j ∘ a) (hQr (hτ.map _ _ ha))
      have hd : L.IsDefinableSetOver (range j)
          {Y : Fin D₁.n × Fin n → K₁ | ((fun i l => Y (i, l)), j ∘ a) ∈ G₁} :=
        hG₁.comp (g := fun Y : Fin D₁.n × Fin n → K₁ => ((fun i l => Y (i, l)), j ∘ a))
          (.prodMk (by fun_prop) (.const_tuple fun l => hj _))
      obtain ⟨Y₀, hY₀⟩ := j.exists_comp_mem hd ⟨fun p => Y p.1 p.2, hY⟩
      have hu (i : Fin D₁.n) : ∃ u, rep₀ u fun l => Y₀ (i, l) := by
        obtain ⟨m, hm⟩ := h₂ _ _ hY₀ i
        exact hrep.exists_of_comp m (fun l => Y₀ (i, l)) hm
      choose u hu using hu
      exact ⟨u, a, ha, h₃ _ _ hY₀ _ _ (fun i => ⟨jM (u i), hrep.map _ _ (hu i), hX u i⟩)
        (hQr (hτ.map _ _ ha))⟩
    · refine (pointRel_iff_mem hrep.unique hc (hX₂ u u')).symm.trans ((h₄.eq_iff _ _).trans ?_)
      constructor
      · rintro ⟨a, h₅, h₆⟩
        obtain ⟨t, ht⟩ := hval h₅
        obtain ⟨t', ht'⟩ := hval h₆
        have h := hτ.unique _ _ _ ((hΓ ht a).1 h₅) ((hΓ ht' a).1 h₆)
        exact ⟨t, ht, hf h ▸ ht'⟩
      · rintro ⟨t, ht, ht'⟩
        obtain ⟨a, ha⟩ := hτ.exists_rep₁ (f t)
        exact ⟨a, (hΓ ht a).2 ha, (hΓ ht' a).2 ha⟩
    · exact (pointRel_iff_mem hrep.unique hc (hX₃ u u' u'')).symm.trans
        ((h₄.add_iff _ _ _).trans (hop (map_add f) u u' u''))
    · exact (pointRel_iff_mem hrep.unique hc (hX₃ u u' u'')).symm.trans
        ((h₄.mul_iff _ _ _).trans (hop (map_mul f) u u' u''))
  -- these relations are definable in `M₀`
  have hjM (x : M₀) : jM x ∈ L'.dcl M₁ (jM '' univ) :=
    (L'.dcl M₁).le_closure _ (mem_image_of_mem _ (mem_univ x))
  let D₀ := h₅.interpRing (L' := L')
    (DefinableOver.comp (jM.isDefinableSetOver_comp (A := univ)
      ((hE.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i => hjM _)))
        (g := fun p : (Fin D₁.n → M₀) × (Fin D₁.n → M₀) => Sum.elim p.1 p.2) (by fun_prop))
    (DefinableOver.comp (jM.isDefinableSetOver_comp (A := univ)
      ((hA.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i => hjM _)))
        (g := fun p : ((Fin D₁.n → M₀) × (Fin D₁.n → M₀)) × (Fin D₁.n → M₀) =>
          Sum.elim (Sum.elim p.1.1 p.1.2) p.2) (by fun_prop))
    (DefinableOver.comp (jM.isDefinableSetOver_comp (A := univ)
      ((hP.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i => hjM _)))
        (g := fun p : ((Fin D₁.n → M₀) × (Fin D₁.n → M₀)) × (Fin D₁.n → M₀) =>
          Sum.elim (Sum.elim p.1.1 p.1.2) p.2) (by fun_prop))
  have hD₀ (u : Fin D₁.n → M₀) (t : T₀) : Γ u t ↔ u ∈ D₀.carrier ∧ D₀.proj u = t :=
    h₅.interpRing_iff _ _ _ u t
  refine ⟨D₀, (congrArg _ (funext fun p => propext ?_)).mp (DefinableOver.comp
    (j.isDefinableSetOver_comp (A := univ) (image_univ (f := j) ▸ hG₀))
      (g := fun p : (Fin D₁.n → Fin n → K₀) × (Fin m → K₀) =>
        Sum.elim (fun r : Fin D₁.n × Fin n => p.1 r.1 r.2) p.2) (by fun_prop))⟩
  have h₆ : (j ∘ Sum.elim (fun r : Fin D₁.n × Fin n => p.1 r.1 r.2) p.2) =
      pt (fun i => j ∘ p.1 i, j ∘ p.2) := by
    ext (i | i) <;> rfl
  rw [mem_ofPred_eq, h₆]
  constructor
  · intro h
    have h : ((fun i => j ∘ p.1 i), j ∘ p.2) ∈ G₁ := h
    have hu (i : Fin D₁.n) : ∃ u, rep₀ u (p.1 i) := by
      obtain ⟨m, hm⟩ := h₂ _ _ h i
      exact hrep.exists_of_comp m (p.1 i) hm
    choose u hu using hu
    obtain ⟨t₁, ht₁, ht₂⟩ := h₄.unique _ _ _ h h
    obtain ⟨t, ht⟩ := hτ.exists_of_comp _ _ ht₁
    obtain ⟨h₇, h₈⟩ := (hD₀ u t).1 ⟨p.2, ht, h₃ _ _ h _ _
      (fun i => ⟨jM (u i), hrep.map _ _ (hu i), hX u i⟩) ⟨t₁, ht₁, ht₂⟩⟩
    exact ⟨u, h₇, hu, h₈ ▸ ht⟩
  · rintro ⟨u, hu, hu', ht⟩
    have h₇ := hτ.map _ _ ht
    exact h₃ _ _ ((hΓ ((hD₀ u _).2 ⟨hu, rfl⟩) _).2 h₇) _ _
      (fun i => ⟨jM (u i), hX u i, hrep.map _ _ (hu' i)⟩) (hQr h₇)

end Transfer

/-! ### Fields -/

section Field

variable {L : Language.{u, v}} {K₀ : Type w} {K₁ : Type w₁} [Field K₀] [Field K₁] [L.Structure K₀]
  [L.Structure K₁] (j : K₀ ↪ₑ[L] K₁)

/-- An elementary embedding of fields that preserves the addition and the multiplication is a
homomorphism of rings. -/
def ringHomOfElementary (hadd : ∀ x y, j (x + y) = j x + j y)
    (hmul : ∀ x y, j (x * y) = j x * j y) : K₀ →+* K₁ :=
  have h₀ : j 0 = 0 := by simpa using hadd 0 0
  { toFun := j
    map_zero' := h₀
    map_one' := by
      have h₁ : j 1 ≠ 0 := fun h => one_ne_zero (j.injective (h.trans h₀.symm))
      have h₂ := hmul 1 1
      rw [mul_one] at h₂
      exact (mul_eq_left₀ h₁).1 h₂.symm
    map_add' := hadd
    map_mul' := hmul }

/-- The elements of a field as their own representatives. -/
theorem isCompatible_field (hadd : ∀ x y, j (x + y) = j x + j y)
    (hmul : ∀ x y, j (x * y) = j x * j y) : IsCompatible j (ringHomOfElementary j hadd hmul)
      (fun t (a : Fin 1 → K₀) => a 0 = t) fun t (a : Fin 1 → K₁) => a 0 = t where
  unique _ _ _ h h' := h.symm.trans h'
  exists_rep₀ t := ⟨fun _ => t, rfl⟩
  exists_rep₁ t := ⟨fun _ => t, rfl⟩
  map _ _ h := congrArg j h
  exists_of_comp _ a _ := ⟨a 0, rfl⟩

variable {L' : Language.{u', v'}} {M₀ : Type w'} {M₁ : Type w₁'} [L'.Structure M₀]
  [L'.Structure M₁] {n : ℕ} {inc₀ : M₀ → Fin n → K₀} {inc : M₁ → Fin n → K₁}

/-- **The transfer, for structures on a set of points.** Let `j : K₀ → K₁` be an elementary
embedding of fields with additional structure, and let `jM : M₀ → M₁` be an elementary embedding of
structures whose elements are points of `K₀ ^ n` and of `K₁ ^ n`. Suppose that the relations of `M₁`
are definable in `K₁` over the image of `K₀`, and that the points of `M₁` that come from `K₀` are
the points of `M₀`. If the field `K₁` is interpretable in `M₁` by a map that is definable in `K₁`,
then the field `K₀` is interpretable in `M₀` by a map that is definable in `K₀`. -/
theorem exists_interpRing_of_elementary_points [DefinableField L K₁]
    (hadd : ∀ x y, j (x + y) = j x + j y) (hmul : ∀ x y, j (x * y) = j x * j y)
    (jM : M₀ ↪ₑ[L'] M₁) (hinc : Function.Injective inc) (hjM : ∀ x i, inc (jM x) i = j (inc₀ x i))
    (hpt : ∀ y : Fin n → K₀, (fun i => j (y i)) ∈ range inc → ∃ x, inc₀ x = y)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M₁)), L'.IsDefinableSetOver (∅ : Set M₁) S →
      L.IsDefinableSetOver (range j)
        {z : Fin k × Fin n → K₁ | ∃ x ∈ S, ∀ i l, z (i, l) = inc (x i) l})
    (D₁ : Trichotomy.InterpRing L' M₁ K₁) (hD₁ : L.DefinableOver (univ : Set K₁)
      fun p : (Fin D₁.n → Fin n → K₁) × K₁ =>
        ∃ u ∈ D₁.carrier, (fun i => inc (u i)) = p.1 ∧ D₁.proj u = p.2) :
    ∃ D₀ : Trichotomy.InterpRing L' M₀ K₀, L.DefinableOver (univ : Set K₀)
      fun p : (Fin D₀.n → Fin n → K₀) × K₀ =>
        ∃ u ∈ D₀.carrier, (fun i => inc₀ (u i)) = p.1 ∧ D₀.proj u = p.2 := by
  have hrep : IsCompatible j jM (fun m z => inc₀ m = z) fun m z => inc m = z :=
    { unique := fun _ _ _ h h' => hinc (h.trans h'.symm)
      exists_rep₀ := fun m => ⟨_, rfl⟩
      exists_rep₁ := fun m => ⟨_, rfl⟩
      map := fun m z h => h ▸ funext (hjM m)
      exists_of_comp := fun m z h => hpt z ⟨m, h⟩ }
  have hdef' (k : ℕ) (S : Set (Fin k → M₁)) (hS : L'.IsDefinableSetOver (∅ : Set M₁) S) :
      L.IsDefinableSetOver (range j)
        {z : Fin k × Fin n → K₁ | ∃ x ∈ S, ∀ i, inc (x i) = fun l => z (i, l)} := by
    refine (congrArg _ (funext fun z => propext (exists_congr fun x => ?_))).mp (hdef k S hS)
    exact and_congr_right fun _ => ⟨fun h i => funext fun l => (h i l).symm,
      fun h i l => (congrFun (h i) l).symm⟩
  have hD₁' : L.DefinableOver (univ : Set K₁) fun q : (Fin D₁.n → Fin n → K₁) × (Fin 1 → K₁) =>
      ∃ u ∈ D₁.carrier, (∀ i, inc (u i) = q.1 i) ∧ q.2 0 = D₁.proj u := by
    refine (congrArg _ (funext fun q => propext (exists_congr fun u => ?_))).mp (hD₁.comp
      (g := fun q : (Fin D₁.n → Fin n → K₁) × (Fin 1 → K₁) => (q.1, q.2 0)) (by fun_prop))
    exact and_congr_right fun _ => and_congr ⟨congrFun, funext⟩ eq_comm
  obtain ⟨D₀, hD₀⟩ := exists_interpRing_transfer j jM hrep hdef'
    (f := ringHomOfElementary j hadd hmul) j.injective (isCompatible_field j hadd hmul)
    (by fun_prop) (by fun_prop) (by fun_prop) D₁ hD₁'
  refine ⟨D₀, (congrArg _ (funext fun p => propext (exists_congr fun u => ?_))).mp (hD₀.comp
    (g := fun p : (Fin D₀.n → Fin n → K₀) × K₀ => (p.1, fun _ : Fin 1 => p.2)) (by fun_prop))⟩
  exact and_congr_right fun _ => and_congr ⟨funext, congrFun⟩ eq_comm

end Field

end P0021
