module

public import Formalized.Common.OMinimalDim
import Formalized.Common.OMinimalFiniteFibers
import Formalized.Common.OMinimalTopologySort
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Cell.Chart

/-!
# The dimension of a definable set by projections

The dimension of a definable set `A` of tuples in an o-minimal structure can be described without
any theory: it is at least `d` if for some choice of `d` coordinates the projection of `A` to these
coordinates contains an open box (`P0010.DimGE`). We show that this is the usual dimension, if the
order is dense and has no end points (`P0010.dimGE_iff`, `P0010.hasDim_iff`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0010

/-- The **dimension** of the set `A` of tuples is at least `d`: for some choice `σ` of `d`
coordinates, the projection of `A` to these coordinates contains an open box, that is, a product of
`d` open intervals `(a i, b i)` with `a i < b i`. For `d = 0` this says that `A` is not empty. (The
definition is used only for ordered fields. There the order is dense, and these intervals are not
empty.) -/
def DimGE {U : Type w} [LinearOrder U] {α : Type*} (d : ℕ) (A : Set (α → U)) : Prop :=
  ∃ (σ : Fin d → α) (a b : Fin d → U), (∀ i, a i < b i) ∧
    ∀ x : Fin d → U, (∀ i, a i < x i ∧ x i < b i) → ∃ y ∈ A, y ∘ σ = x

/-- The dimension of the set `A` of tuples is `d`. -/
def HasDim {U : Type w} [LinearOrder U] {α : Type*} (d : ℕ) (A : Set (α → U)) : Prop :=
  DimGE d A ∧ ¬ DimGE (d + 1) A

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [L.IsOrdered] [L.Structure U]
  [L.OrderedStructure U] [L.IsOMinimal U] [DenselyOrdered U] [NoMinOrder U] [NoMaxOrder U]
  [Nonempty U]

omit [L.IsOMinimal U] [NoMinOrder U] [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.Structure U]
  [L.OrderedStructure U] in
/-- A set of dimension at least `k` has dimension at least `d` for all `d ≤ k`. -/
theorem DimGE.mono {α : Type*} {A : Set (α → U)} {d k : ℕ} (hdk : d ≤ k) (h : DimGE k A) :
    DimGE d A := by
  obtain ⟨σ, a, b, hab, h⟩ := h
  choose c hc using fun i => exists_between (hab i)
  refine ⟨σ ∘ Fin.castLE hdk, a ∘ Fin.castLE hdk, b ∘ Fin.castLE hdk, fun i => hab _,
    fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := h (fun i => if hi : i.1 < d then x ⟨i, hi⟩ else c i) fun i => by
    by_cases hi : i.1 < d
    · simp only [hi, dite_true]
      exact hx ⟨i, hi⟩
    · simp only [hi, dite_false]
      exact hc i
  refine ⟨y, hy, funext fun i => ?_⟩
  have h₁ := congrFun hyx (Fin.castLE hdk i)
  simpa using h₁

/-- **The dimension by projections.** For a definable set the dimension in the sense of `DimGE` is
the usual dimension. -/
theorem dimGE_iff {n : ℕ} {A : Set (Fin n → U)} (hA : L.IsDefinableSetOver (univ : Set U) A)
    {d : ℕ} : DimGE d A ↔ (d : WithBot ℕ∞) ≤ L.dimension U A := by
  let _ := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  constructor
  · rintro ⟨σ, a, b, hab, h⟩
    rw [← dimension_box (L := L) hab]
    refine (dimension_mono fun x hx => h x hx).trans (dimension_image_le (L := L) (M := U)
      (f := fun y : Fin n → U => y ∘ σ) (by fun_prop) hA)
  · intro hd
    have hne : A.Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := U)]
      intro h
      rw [h, le_bot_iff] at hd
      exact WithBot.coe_ne_bot hd
    rw [dimension_eq_dim_image (c := fun x => x) (fun _ _ h => h) .id hA, image_id'] at hd
    obtain ⟨k, hk, C, hCA, hC⟩ := TauCeti.OMinimalStructure.exists_dim_eq_natCast
      (S := L.oMinimalStructure U) hne
    have hdk : d ≤ k := by
      rw [hk] at hd
      exact_mod_cast hd
    obtain ⟨ι, -, hU, hUo, -⟩ := hC.exists_isOpen_image_comp
    obtain ⟨u, hu⟩ := hU.nonempty
    obtain ⟨a, b, hab, hbox⟩ := exists_box_subset_of_mem_nhds (hUo.mem_nhds hu)
    refine DimGE.mono hdk ⟨ι, a, b, fun i => (hab i).1.trans (hab i).2, fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hbox x hx
    exact ⟨y, hCA hy, hyx⟩

/-- For a definable set, `HasDim d` says that the usual dimension is `d`. -/
theorem hasDim_iff {n : ℕ} {A : Set (Fin n → U)} (hA : L.IsDefinableSetOver (univ : Set U) A)
    {d : ℕ} : HasDim d A ↔ L.dimension U A = d := by
  rw [HasDim, dimGE_iff (L := L) hA, dimGE_iff (L := L) hA]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine le_antisymm ?_ h₁
    rw [not_le] at h₂
    have h₃ : A.Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := U)]
      intro h
      rw [h, le_bot_iff] at h₁
      exact WithBot.coe_ne_bot h₁
    obtain ⟨m, hm⟩ := exists_dimension_eq L U (Fin n → U)
    obtain ⟨k, -, hk⟩ := hm A h₃
    rw [hk] at h₂ ⊢
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h₂)
  · intro h
    rw [h]
    exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self d⟩

end P0010
