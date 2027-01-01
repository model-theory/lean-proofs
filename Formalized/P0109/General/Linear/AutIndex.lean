module

public import Formalized.P0109.General.Linear.AutDim
public import Formalized.P0109.General.Linear.PointGroup

/-!
# Groups of automorphisms of full dimension have finite index

Let `K` be a saturated o-minimal expansion of an ordered field, let `c` be the structure constants
of a Lie algebra on `K ^ n` whose Killing form is non-degenerate, and let `S` be a group of points
of dimension `n` that acts on this Lie algebra by an injective definable homomorphism `M`. Then the
image of `S` has finite index in the group of all automorphisms (`exists_finite_representatives`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

section Algebra

variable {K : Type*} [Field K] {n : ℕ} {c : Fin n → Fin n → Fin n → K}

theorem IsConstAut.mul {A B : Matrix (Fin n) (Fin n) K} (hA : IsConstAut c A)
    (hB : IsConstAut c B) : IsConstAut c (A * B) := by
  obtain ⟨⟨A', h₁, h₂⟩, h₃⟩ := hA
  obtain ⟨⟨B', h₄, h₅⟩, h₆⟩ := hB
  refine ⟨⟨B' * A', ?_, ?_⟩, fun x y => ?_⟩
  · rw [mul_assoc, ← mul_assoc B, h₄, one_mul, h₁]
  · rw [mul_assoc, ← mul_assoc A', h₂, one_mul, h₅]
  · rw [← Matrix.mulVec_mulVec, h₆, h₃, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The entries of a matrix. -/
def ofMat {K : Type*} (A : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → K := fun p => A p.1 p.2

@[simp] theorem toMat_ofMat {K : Type*} (A : Matrix (Fin n) (Fin n) K) : toMat (ofMat A) = A := rfl

end Algebra

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n]
  {κ : Cardinal.{w}} {D : Set K} {c : Fin n → Fin n → Fin n → K}

/-- Let `c` be the structure constants of a Lie algebra on `K ^ n` whose Killing form is
non-degenerate, and let `M` be an injective definable homomorphism from the group `S`, which has
dimension `n`, to the automorphism group of this Lie algebra. Then there are finitely many
automorphisms `F i` such that every automorphism is of the form `F i * M s`. -/
theorem exists_finite_representatives (hK : IsBig L K κ)
    (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s)) (hD : #D < κ)
    (hcD : ∀ i j k, c i j k ∈ L.dcl K D) (hc : IsLieConst c) (hn : IsNondegConst c)
    {M : S → Matrix (Fin n) (Fin n) K} (hM : ∀ i j, L.DefinableOver D fun s => M s i j)
    (hmul : ∀ s t, M (s * t) = M s * M t) (hinj : Function.Injective M)
    (haut : ∀ s, IsConstAut c (M s)) :
    ∃ (m : ℕ) (F : Fin m → Matrix (Fin n) (Fin n) K), (∀ i, IsConstAut c (F i)) ∧
      ∀ A, IsConstAut c A → ∃ i s, A = F i * M s := by
  have hone : M 1 = 1 := by
    obtain ⟨⟨B, -, hB⟩, -⟩ := haut 1
    have h₁ := hmul 1 1
    rw [mul_one] at h₁
    calc M 1 = B * M 1 * M 1 := by rw [hB, one_mul]
      _ = B * (M 1 * M 1) := mul_assoc _ _ _
      _ = 1 := by rw [← h₁, hB]
  -- a definable representative of every coset
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let E : (Fin n × Fin n → K) → Set (Fin (n * n) → K) := fun a =>
    {y | ∃ s : S, ∀ i j, y (e (i, j)) = ∑ k, a (i, k) * M s k j}
  have hE : L.DefinableOver D E := by
    refine .ofPred (.exists_pointGroup (.forall_finite fun i => .forall_finite fun j =>
      .eq (by fun_prop) (.sum fun k => .mul (by fun_prop) ((hM k j).comp .snd))))
  let rep : (Fin n × Fin n → K) → Fin n × Fin n → K := fun a p => pickTuple (E a) (e p)
  have hrep : L.DefinableOver D rep := by
    have h₁ : L.DefinableOver D fun a => pickTuple (E a) := definableOver_pickTuple hE
    exact .pi fun p => (DefinableOver.apply (e p)).comp h₁
  have hEmul : ∀ a s, E (ofMat (toMat a * M s)) = E a := by
    intro a s
    ext y
    have h₁ : ∀ s' i j, ∑ k, ofMat (toMat a * M s) (i, k) * M s' k j =
        ∑ k, a (i, k) * M (s * s') k j := fun s' i j => by
      have h₂ : toMat a * M s * M s' = toMat a * M (s * s') := by rw [hmul, mul_assoc]
      exact congrFun (congrFun h₂ i) j
    constructor
    · rintro ⟨s', hs'⟩
      exact ⟨s * s', fun i j => (hs' i j).trans (h₁ s' i j)⟩
    · rintro ⟨s', hs'⟩
      refine ⟨s⁻¹ * s', fun i j => (hs' i j).trans ?_⟩
      rw [h₁, mul_inv_cancel_left]
  -- the representative belongs to the coset
  have hmem : ∀ a, ∃ s, toMat a = toMat (rep a) * M s := by
    intro a
    have h₁ : L.IsDefinableSetOver (univ : Set K) (E a) := by
      refine DefinableOver.isDefinableSetOver (hE.mono (subset_univ D)) (.const_tuple fun p => ?_)
      exact (L.dcl K).le_closure _ (mem_univ _)
    obtain ⟨s, hs⟩ := pickTuple_mem h₁ ⟨fun q => a (e.symm q), 1, fun i j => by
      beta_reduce
      rw [hone, e.symm_apply_apply]
      exact (congrFun (congrFun (mul_one (toMat a)) i) j).symm⟩
    have h₂ : toMat (rep a) = toMat a * M s := Matrix.ext fun i j => hs i j
    refine ⟨s⁻¹, ?_⟩
    rw [h₂, mul_assoc, ← hmul, mul_inv_cancel, hone, mul_one]
  have hrepaut : ∀ a, IsConstAut c (toMat a) → IsConstAut c (toMat (rep a)) := by
    intro a ha
    obtain ⟨s, hs⟩ := hmem a
    have h₁ : toMat (rep a) = toMat a * M s⁻¹ := by
      rw [hs, mul_assoc, ← hmul, mul_inv_cancel, hone, mul_one]
    rw [h₁]
    exact ha.mul (haut _)
  -- the representatives of automorphisms are definable over `D`
  have key : ∀ a, IsConstAut c (toMat a) → crd (rep a) ⊆ L.dcl K D := by
    intro a ha
    obtain ⟨s, hs⟩ := exists_isGen_pt hK hS (hK.mk_union_lt hD (hK.mk_crd_lt a))
    let t : Fin n × Fin n → K := ofMat (toMat a * M s)
    have ht : IsConstAut c (toMat t) := ha.mul (haut s)
    have h₁ : rep t = rep a := by
      funext p
      exact congrArg (fun A => pickTuple A (e p)) (hEmul a s)
    refine crd_subset_of_indep (D' := D ∪ crd a) (y := t)
      (subset_union_left.trans ((L.dcl K).le_closure _)) (hrep.crd_subset a) ?_ ?_
    · rw [← h₁]
      exact hrep.crd_subset t
    · have h₂ : dim L (D ∪ crd a) (pt L K s) = n := (isGen_iff_dim.1 hs).trans (Fintype.card_fin n)
      refine (dim_isConstAut_le hK hD hcD hc hn ht).trans (h₂.symm.le.trans ?_)
      refine dim_le_of_crd_subset (crd_pt_subset_iff.2 ?_)
      -- `s` is the only element with `toMat t = toMat a * M s`
      obtain ⟨⟨B, -, hBA⟩, -⟩ := ha
      have h₃ : ∀ p, a p ∈ L.dcl K (D ∪ crd a ∪ crd t) := fun p =>
        (L.dcl K).le_closure _ (.inl (.inr ⟨p, rfl⟩))
      have h₄ : ∀ p, t p ∈ L.dcl K (D ∪ crd a ∪ crd t) := fun p =>
        (L.dcl K).le_closure _ (.inr ⟨p, rfl⟩)
      have hM' : ∀ i j, L.DefinableOver (D ∪ crd a ∪ crd t) fun s => M s i j := fun i j =>
        (hM i j).mono (subset_union_left.trans subset_union_left)
      refine definableOver_of_pt_graph ((congrArg _ (funext fun p => propext ?_)).mp
        (.exists_pointGroup (P := fun (p : K × (Fin n → K)) (s' : S) =>
          pt L K s' = p.2 ∧ ∀ i j, t (i, j) = ∑ k, a (i, k) * M s' k j) (.and (by fun_prop)
            (.forall_finite fun i => .forall_finite fun j => .eq (.const (h₄ _))
              (.sum fun k => .mul (.const (h₃ _)) ((hM' k j).comp .snd))))))
      constructor
      · rintro ⟨s', h₅, h₆⟩
        have h₇ : toMat a * M s = toMat a * M s' := Matrix.ext h₆
        have h₈ := congrArg (B * ·) h₇
        simp only [← mul_assoc, hBA, one_mul] at h₈
        rwa [← hinj h₈] at h₅
      · intro h₅
        exact ⟨s, h₅, fun _ _ => rfl⟩
  have hfin : {x | ∃ a, IsConstAut c (toMat a) ∧ rep a = x}.Finite := by
    have h₁ : L.DefinableOver D fun x => ∃ a, IsConstAut c (toMat a) ∧ rep a = x :=
      .exists_tuple (.and ((definableOver_isConstAut hcD).comp .snd)
        (.eq_tuple (hrep.comp .snd) .fst))
    refine hK.finite_of_crd_subset hD (h₁.mono (subset_univ D)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact key a ha
  -- enumerate the representatives
  have : Finite {x | ∃ a, IsConstAut c (toMat a) ∧ rep a = x} := hfin
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin {x | ∃ a, IsConstAut c (toMat a) ∧ rep a = x}
  refine ⟨m, fun i => toMat (g.symm i).1, fun i => ?_, fun A hA => ?_⟩
  · obtain ⟨a, ha, h₁⟩ := (g.symm i).2
    beta_reduce
    rw [← h₁]
    exact hrepaut a ha
  · obtain ⟨s, hs⟩ := hmem (ofMat A)
    refine ⟨g ⟨rep (ofMat A), ofMat A, hA, rfl⟩, s, ?_⟩
    beta_reduce
    rw [g.symm_apply_apply]
    exact hs

end P0109.General
