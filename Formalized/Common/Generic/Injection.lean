module

public import Formalized.Common.Generic.Points
import Formalized.Common.SaturatedDefinable
import Mathlib.SetTheory.Cardinal.NatCard
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# Definable injections into `K ^ d`

Let `K` be a saturated o-minimal expansion of an ordered field, and let `T` be a subset of `K ^ n`
that is definable without parameters. We prove: if all points of `T` have dimension at most `d`, and
if `d` is positive, then there is a map from `T` to `K ^ d` that is injective and definable without
parameters (`IsBig.exists_definableOver_injOn`).

A point of dimension at most `d` is determined by `d` of its coordinates, in the following sense: it
belongs to a set `S` that is definable without parameters and on which these `d` coordinates are an
injective map. There are fewer than `κ` sets that are definable without parameters. By saturation
finitely many of the sets `S` cover `T`. If `f₁` and `f₂` are definable injections of `S₁` and of
`S₂` into `K ^ d`, then we get a definable injection of the union: move the values of `f₁` into the
set of the points with positive coordinates and the values of `f₂` into the set of the points with
negative coordinates.
-/

@[expose] public section

open Set Cardinal Topology

universe u v w

namespace FirstOrder.Language

open CoordSpace

section ToPos

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An injective map of an ordered field to the set of its positive elements. -/
private noncomputable def toPos (y : K) : K := if 0 ≤ y then y + 1 else (1 - y)⁻¹

/-- The values of `toPos` are positive. -/
private theorem toPos_pos (y : K) : 0 < toPos y := by
  unfold toPos
  split_ifs with h
  · linarith
  · exact inv_pos.2 (by linarith)

/-- The map `toPos` is injective. -/
private theorem toPos_injective : Function.Injective (toPos : K → K) := by
  have h₁ {y : K} (hy : ¬ 0 ≤ y) : (1 - y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  intro y z h
  unfold toPos at h
  split_ifs at h with hy hz hz
  · linarith
  · linarith [h₁ hz]
  · linarith [h₁ hy]
  · linarith [inv_injective h]

omit [IsStrictOrderedRing K] in
/-- The map `toPos` is definable without parameters. -/
private theorem definableOver_toPos {L : Language.{u, v}} [L.IsOrdered] [L.Structure K]
    [L.OrderedStructure K] [DefinableField L K] :
    L.DefinableOver (∅ : Set K) (toPos : K → K) := by
  have h := DefinableOver.ite (L := L) (A := (∅ : Set K)) (P := fun y : K => 0 ≤ y)
    (f := fun y => y + 1) (g := fun y => (1 - y)⁻¹) (by fun_prop) (by fun_prop) (by fun_prop)
  refine (congrArg _ (funext fun y => ?_)).mp h
  unfold toPos
  split_ifs <;> rfl

end ToPos

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [L.IsOrdered] [L.Structure K] [L.OrderedStructure K] [DefinableField L K] {n d : ℕ}

/-- If the sets `S₁` and `S₂` have definable injections into `K ^ d`, then their union has one. -/
private theorem exists_definableOver_injOn_union (hd : 0 < d) {S₁ S₂ : Set (Fin n → K)}
    (hS₁ : L.IsDefinableSetOver (∅ : Set K) S₁)
    (h₁ : ∃ f : (Fin n → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧ InjOn f S₁)
    (h₂ : ∃ f : (Fin n → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧ InjOn f S₂) :
    ∃ f : (Fin n → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧ InjOn f (S₁ ∪ S₂) := by
  classical
  obtain ⟨f₁, hf₁, hf₁'⟩ := h₁
  obtain ⟨f₂, hf₂, hf₂'⟩ := h₂
  have hpos : L.DefinableOver (∅ : Set K) (toPos : K → K) := definableOver_toPos
  -- the coordinates of the images of the points of `S₁` are positive, the others are negative
  refine ⟨fun x l => if x ∈ S₁ then toPos (f₁ x l) else -toPos (f₂ x l), by
    fun_prop (disch := assumption), fun x hx y hy hxy => ?_⟩
  by_cases hx₁ : x ∈ S₁ <;> by_cases hy₁ : y ∈ S₁ <;>
    simp only [hx₁, hy₁, ite_true, ite_false] at hxy
  · exact hf₁' hx₁ hy₁ (funext fun l => toPos_injective (congrFun hxy l))
  · have h₀ := congrFun hxy ⟨0, hd⟩
    linarith [toPos_pos (f₁ x ⟨0, hd⟩), toPos_pos (f₂ y ⟨0, hd⟩)]
  · have h₀ := congrFun hxy ⟨0, hd⟩
    linarith [toPos_pos (f₂ x ⟨0, hd⟩), toPos_pos (f₁ y ⟨0, hd⟩)]
  · exact hf₂' (hx.resolve_left hx₁) (hy.resolve_left hy₁)
      (funext fun l => toPos_injective (neg_injective (congrFun hxy l)))

variable [TopologicalSpace K] [OrderTopology K] [L.IsOMinimal K]

omit [OrderTopology K] in
/-- A point `a` of dimension at most `d` lies in a set `S` that is definable without parameters and
has a definable injection into `K ^ d`: the point is determined by `d` of its coordinates. -/
private theorem exists_definableOver_injOn_of_dim_le {a : Fin n → K}
    (ha : dim L (∅ : Set K) a ≤ d) : ∃ S : Set (Fin n → K),
      L.IsDefinableSetOver (∅ : Set K) S ∧ a ∈ S ∧
      ∃ f : (Fin n → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧ InjOn f S := by
  classical
  have hc : (L.dcl K).IsPregeometry := isPregeometry_dcl
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver ∅ (crd a)
  have hIf : I.Finite := (finite_crd a).subset hI.subset
  have hId : I.ncard ≤ d := (hc.rk_eq_ncard hIf hI).symm.trans_le ha
  -- the elements of the basis are coordinates of `a`
  have : Finite I := hIf
  choose i hi using fun c : I => (crd_pi a ▸ hI.subset c.2 : c.1 ∈ range a)
  let e : I ≃ Fin I.ncard := Finite.equivFin I
  let f (b : Fin n → K) (l : Fin d) : K :=
    if h : (l : ℕ) < I.ncard then b (i (e.symm ⟨l, h⟩)) else 0
  have hf : L.DefinableOver (∅ : Set K) f := by
    refine .pi fun l => ?_
    by_cases h : (l : ℕ) < I.ncard <;> simp only [f, h, dite_true, dite_false] <;> fun_prop
  have hfa : crd a ⊆ L.dcl K (∅ ∪ crd (f a)) := by
    refine hI.subset_closure.trans ((L.dcl K).monotone (union_subset_union_right _ fun c hc => ?_))
    rw [crd_pi]
    refine ⟨⟨e ⟨c, hc⟩, (e ⟨c, hc⟩).2.trans_le hId⟩, ?_⟩
    simp [f, hi]
  obtain ⟨g, hg, hga⟩ := exists_definableOver_eq hfa
  refine ⟨{b | g (f b) = b}, ?_, hga, f, hf, fun b hb c hc hbc => ?_⟩
  · change L.DefinableOver (∅ : Set K) fun b : Fin n → K => g (f b) = b
    fun_prop
  · exact hb.symm.trans ((congrArg g hbc).trans hc)

omit [OrderTopology K] in
/-- **Definable injections.** Let `T` be a set of tuples that is definable without parameters in the
saturated structure `K`, and suppose that the dimension of the points of `T` is at most `d`, where
`d` is positive. Then there is a map from `T` to `K ^ d` that is injective and definable without
parameters. -/
theorem IsBig.exists_definableOver_injOn {κ : Cardinal.{w}} (hK : IsBig L K κ)
    (hd : 0 < d) {T : Set (Fin n → K)} (hT : L.IsDefinableSetOver (∅ : Set K) T)
    (h : ∀ a ∈ T, dim L (∅ : Set K) a ≤ d) :
    ∃ f : (Fin n → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧ InjOn f T := by
  classical
  -- a set is good if it has a definable injection into `K ^ d`
  let P (S : Set (Fin n → K)) : Prop :=
    ∃ f : (Fin n → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧ InjOn f S
  -- finitely many good sets that are definable without parameters cover `T`
  let γ := {S : Set (Fin n → K) // (∅ : Set K).Definable L S}
  obtain ⟨s, hs⟩ : ∃ s : Finset γ, ∀ x ∈ T, ∃ S ∈ s, P S.1 ∧ x ∈ S.1 := by
    by_contra hcon
    push Not at hcon
    have hγ (S : γ) : (univ : Set K).Definable L {x | x ∈ T ∧ (P S.1 → x ∉ S.1)} := by
      obtain ⟨S, hS⟩ := S
      have h₁ : L.IsDefinableSetOver (∅ : Set K) S := isDefinableSetOver_iff_definable.2 hS
      have h₂ : L.DefinableOver (∅ : Set K) fun x : Fin n → K => x ∈ T ∧ (P S → x ∉ S) := by
        fun_prop (disch := assumption)
      exact (definableOver_iff_definable.1 h₂).mono (empty_subset _)
    obtain ⟨x, hx⟩ := hK.isSaturated.exists_forall_mem hK.aleph0_lt.le
      (mk_definable_lt hK.aleph0_lt hK.card_lt (by simpa using aleph0_pos.trans hK.aleph0_lt) n) hγ
      fun s => (hcon s).imp fun x hx S hS => ⟨hx.1, hx.2 S hS⟩
    obtain ⟨S, hS, hxS, hS'⟩ := exists_definableOver_injOn_of_dim_le
      (h x (hx ⟨∅, isDefinableSetOver_iff_definable.1 (.const_prop False)⟩).1)
    exact (hx ⟨S, isDefinableSetOver_iff_definable.1 hS⟩).2 hS' hxS
  -- the union of finitely many good sets is good
  have key (s : Finset γ) : P {x | ∃ S ∈ s, P S.1 ∧ x ∈ S.1} := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, by fun_prop, fun x hx => by simp at hx⟩
    | insert S s _ ih =>
      by_cases hS : P S.1
      · obtain ⟨f, hf, hf'⟩ := exists_definableOver_injOn_union hd
          (isDefinableSetOver_iff_definable.2 S.2) hS ih
        refine ⟨f, hf, hf'.mono ?_⟩
        rintro x ⟨S', hS', h₁, h₂⟩
        rcases Finset.mem_insert.1 hS' with rfl | hS'
        · exact .inl h₂
        · exact .inr ⟨S', hS', h₁, h₂⟩
      · obtain ⟨f, hf, hf'⟩ := ih
        refine ⟨f, hf, hf'.mono ?_⟩
        rintro x ⟨S', hS', h₁, h₂⟩
        rcases Finset.mem_insert.1 hS' with rfl | hS'
        · exact absurd h₁ hS
        · exact ⟨S', hS', h₁, h₂⟩
  obtain ⟨f, hf, hf'⟩ := key s
  exact ⟨f, hf, hf'.mono fun x hx => hs x hx⟩

end FirstOrder.Language
