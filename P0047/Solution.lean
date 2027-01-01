module

public import Formalized.P0047
public import Formalized.P0047.IntersectionClosed
public import Formalized.P0047.Uniform

/-!
# The chain condition for uniformly definable subgroups in NTP₂ theories does not need normality

The theorems of `P0047.Challenge` with their proofs. The definitions come from
`Formalized.Common.Forking`, `Formalized.Common.IndependenceProperty` and
`Formalized.Common.DefinableGroupFamily`, and the proofs from `Formalized.P0047` and the two other
files that are imported. The comparison of the two files checks that the definitions there and those
in `P0047.Challenge` are the same.
-/

@[expose] public section

open FirstOrder Set

universe u v w w' w''

open FirstOrder.Language

namespace P0047

variable {L : Language.{u, v}} {T : L.Theory}

theorem exists_finite_index (hT : T.IsNTP2) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {m p q : ℕ} (G : Set (Fin m → M)) [Group G] (c : Fin p → M)
    (γ : L.Formula (Fin m ⊕ Fin p)) (hγ : ∀ x, x ∈ G ↔ γ.Realize (Sum.elim x c))
    (μ : L.Formula (((Fin m ⊕ Fin m) ⊕ Fin m) ⊕ Fin p))
    (hμ : ∀ x y z : G, x * y = z ↔ μ.Realize (Sum.elim (Sum.elim (Sum.elim x.1 y.1) z.1) c))
    (φ : L.Formula (Fin m ⊕ Fin q)) (a : ℕ → Fin q → M) (H : ℕ → Subgroup G)
    (hH : ∀ i, ∀ x : G, x ∈ H i ↔ φ.Realize (Sum.elim x.1 (a i))) :
    ∃ j, (⨅ i, H i).relIndex (⨅ i ≠ j, H i) ≠ 0 := by
  have hG : (univ : Set M).Definable L G := by
    rw [show G = {x | γ.Realize (Sum.elim x c)} from ext hγ]
    exact γ.definable_realize_sumElim c
  have hmul : (univ : Set M).Definable L {z : (Fin m ⊕ Fin m) ⊕ Fin m → M | ∃ x y : G,
      z ∘ Sum.inl ∘ Sum.inl = x ∧ z ∘ Sum.inl ∘ Sum.inr = y ∧ z ∘ Sum.inr = (x * y : G)} := by
    convert ((hG.preimage_comp (Sum.inl ∘ Sum.inl : Fin m → (Fin m ⊕ Fin m) ⊕ Fin m)).inter
      ((hG.preimage_comp (Sum.inl ∘ Sum.inr)).inter (hG.preimage_comp Sum.inr))).inter
        (μ.definable_realize_sumElim c) using 1
    ext z
    have hz : Sum.elim (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr)) (z ∘ Sum.inr) =
        z := by
      funext i
      rcases i with (i | i) | i <;> rfl
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact (congrArg (· ∈ G) hx).mpr x.2
      · exact (congrArg (· ∈ G) hy).mpr y.2
      · exact (congrArg (· ∈ G) hxy).mpr (x * y).2
      have := (hμ x y (x * y)).1 rfl
      rw [← hx, ← hy, ← hxy, hz] at this
      exact this
    · rintro ⟨⟨hx, hy, hxy⟩, h⟩
      refine ⟨⟨_, hx⟩, ⟨_, hy⟩, rfl, rfl, congrArg Subtype.val (((hμ _ _ ⟨_, hxy⟩).2 ?_).symm)⟩
      change μ.Realize (Sum.elim (Sum.elim (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr))
        (z ∘ Sum.inr)) c)
      rw [hz]
      exact h
  exact exists_relIndex_ne_zero_of_definable hT hG hmul
    ((empty_definable_iff.2 ⟨φ, rfl⟩).mono (empty_subset _)) a H hH

theorem finite_setOf_infinite_index (hT : T.IsNTP2) {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p)) (c : Fin p → M) {Γ : Type w'}
    [Group Γ] (proj : (Fin m → M) → Γ) (hF : F.Defines c proj) (φ : L.Formula (Fin m ⊕ Fin q))
    {I : Type w''} (a : I → Fin q → M) (H : I → Subgroup Γ)
    (hH : ∀ i x, F.carrier.Realize (Sum.elim x c) →
      (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) :
    {j | (⨅ i, H i).relIndex (⨅ i ≠ j, H i) = 0}.Finite :=
  finite_setOf_relIndex_eq_zero hT hF.interpGroup
    ((empty_definable_iff.2 ⟨φ, rfl⟩).mono (empty_subset _)) a H fun i x hx => hH i x hx

theorem exists_uniform_bound (hT : T.IsNTP2) {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p))
    (φ : L.Formula (Fin m ⊕ Fin q)) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : Fin p → M)
      (Γ : Type w') [Group Γ] (proj : (Fin m → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → Fin q → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        {j | (⨅ i, H i).relIndex (⨅ i ≠ j, H i) = 0 ∨
          n ≤ (⨅ i, H i).relIndex (⨅ i ≠ j, H i)}.encard < n :=
  exists_forall_encard_lt.{u, v, w, w', w''} hT F φ

theorem exists_small_subfamily (hT : T.IsNTP2) {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p))
    (φ : L.Formula (Fin m ⊕ Fin q)) :
    ∃ n : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : Fin p → M)
      (Γ : Type w') [Group Γ] (proj : (Fin m → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → Fin q → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        ∀ s : Finset I, ∃ t ⊆ s, t.card < n ∧
          (∀ i ∈ s, (H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧ (H i).relIndex (⨅ j ∈ t, H j) < n) ∧
          (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧
          (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≤ n ^ s.card :=
  exists_forall_finset_forall_relIndex_lt.{u, v, w, w', w''} hT F φ

theorem not_hasIndependenceProperty_of_inter_closed (hT : T.IsNTP2) {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p)) (c : Fin p → M)
    {Γ : Type w'} [Group Γ] (proj : (Fin m → M) → Γ) (hF : F.Defines c proj)
    (φ : L.Formula (Fin m ⊕ Fin q)) (H : (Fin q → M) → Subgroup Γ)
    (hH : ∀ a x, φ.Realize (Sum.elim x a) ↔ F.carrier.Realize (Sum.elim x c) ∧ proj x ∈ H a)
    (hinter : ∀ a b, ∃ d, H d = H a ⊓ H b) :
    ¬ (L.completeTheory M).HasIndependenceProperty φ :=
  not_hasIndependenceProperty hT hF.interpGroup φ H hH hinter

end P0047
