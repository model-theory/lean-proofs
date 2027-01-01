module

public import Formalized.P0111.Glue

/-!
# P0111: closures and independent sets

Let `S` be a good structure on a type `Ω`.

* `P0111.Str.cl P`: the least strong set that contains the set `P`, which can be infinite. It is the
  union of the hulls of the finite subsets of `P` (`P0111.Str.Good.mem_cl_iff`).
* `P0111.Str.Ind C A B`: the strong sets `A` and `B` are **independent** over `C = A ∩ B`. This
  means that `A ∪ B` is strong, that there are no incidences between `A \ C` and `B \ C`, and that
  every edge between these sets is fully supported by `C`.
* `P0111.Str.Ind.mono_left`, `P0111.Str.Ind.trans`: monotonicity and transitivity.
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} {S : Str Ω} {V A B C D P Q : Set Ω}

/-! ### Intersections and unions of strong sets -/

theorem strongIn_sInter {𝓓 : Set (Set Ω)} (h : ∀ D ∈ 𝓓, S.StrongIn V D) (hne : 𝓓.Nonempty) :
    S.StrongIn V (⋂₀ 𝓓) := by
  obtain ⟨D₀, hD₀⟩ := hne
  refine ⟨⟨(Set.sInter_subset_of_mem hD₀).trans (h D₀ hD₀).subset, fun l hl hl' T hT => ?_,
    fun x hx hx' F hF => ?_⟩, fun X hX hX' => ?_⟩
  · obtain ⟨D, hD, hlD⟩ : ∃ D ∈ 𝓓, l ∉ D := by simpa using hl'
    exact (h D hD).closed.line l hl hlD T (hT.trans (Set.sInter_subset_of_mem hD))
  · obtain ⟨D, hD, hxD⟩ : ∃ D ∈ 𝓓, x ∉ D := by simpa using hx'
    exact (h D hD).closed.point x hx hxD F (hF.trans (Set.sInter_subset_of_mem hD))
  · classical
    -- finitely many of the sets have the same intersection with `X`
    have h₁ : ∀ x, ∃ D ∈ 𝓓, x ∉ ⋂₀ 𝓓 → x ∉ D := fun x => by
      by_cases hx : x ∈ ⋂₀ 𝓓
      · exact ⟨D₀, hD₀, fun h => absurd hx h⟩
      · obtain ⟨D, hD, hxD⟩ : ∃ D ∈ 𝓓, x ∉ D := by simpa using hx
        exact ⟨D, hD, fun _ => hxD⟩
    choose D hD hD' using h₁
    have h₂ : ∀ F : Finset Ω, S.StrongIn V (D₀ ∩ ⋂ x ∈ F, D x) := fun F => by
      induction F using Finset.induction_on with
      | empty => simpa using h D₀ hD₀
      | insert x F _ ih =>
        rw [Finset.set_biInter_insert, Set.inter_left_comm]
        exact (h _ (hD x)).inter ih
    have h₃ : ⋂₀ 𝓓 ⊆ D₀ ∩ ⋂ x ∈ X, D x := Set.subset_inter (Set.sInter_subset_of_mem hD₀)
      (Set.subset_iInter₂ fun x _ => Set.sInter_subset_of_mem (hD x))
    have h₄ : cut X (⋂₀ 𝓓) = cut X (D₀ ∩ ⋂ x ∈ X, D x) := by
      ext x
      rw [mem_cut, mem_cut]
      refine and_congr_right fun hx => ⟨fun h => h₃ h, fun h => ?_⟩
      by_contra hx'
      exact hD' x hx' (Set.mem_iInter₂.1 h.2 x hx)
    rw [h₄]
    refine (h₂ X).gain X hX fun h => hX' fun x hx => ?_
    have := mem_cut.2 ⟨mem_coe.1 hx, h hx⟩
    rw [← h₄] at this
    exact (mem_cut.1 this).2

/-- A set is strong if each of its finite subsets is contained in a strong subset of it. -/
theorem strongIn_of_forall_finset (hA : A ⊆ V)
    (h : ∀ F : Finset Ω, (F : Set Ω) ⊆ A → ∃ D ⊆ A, (F : Set Ω) ⊆ D ∧ S.StrongIn V D) :
    S.StrongIn V A := by
  refine ⟨⟨hA, fun l hl hl' T hT => ?_, fun x hx hx' F hF => ?_⟩, fun X hX hX' => ?_⟩
  · obtain ⟨D, hDA, hTD, hD⟩ := h T hT
    exact hD.closed.line l hl (fun h => hl' (hDA h)) T hTD
  · obtain ⟨D, hDA, hFD, hD⟩ := h F hF
    exact hD.closed.point x hx (fun h => hx' (hDA h)) F hFD
  · obtain ⟨D, hDA, hXD, hD⟩ := h (cut X A) (coe_cut_subset X A)
    have h₁ : cut X A = cut X D := by
      ext x
      exact mem_cut.trans ((and_congr_right fun hx => ⟨fun h => hXD (mem_cut.2 ⟨hx, h⟩),
        fun h => hDA h⟩).trans mem_cut.symm)
    rw [h₁]
    exact hD.gain X hX fun h => hX' (h.trans hDA)

/-! ### Closures -/

/-- The least strong set that contains `P`. -/
def cl (S : Str Ω) (P : Set Ω) : Set Ω := ⋂₀ {D | P ⊆ D ∧ S.StrongIn Set.univ D}

theorem subset_cl (S : Str Ω) (P : Set Ω) : P ⊆ S.cl P := Set.subset_sInter fun _ h => h.1

theorem cl_subset (hD : S.StrongIn Set.univ D) (h : P ⊆ D) : S.cl P ⊆ D :=
  Set.sInter_subset_of_mem ⟨h, hD⟩

theorem strongIn_cl (S : Str Ω) (P : Set Ω) : S.StrongIn Set.univ (S.cl P) :=
  strongIn_sInter (fun _ h => h.2) ⟨Set.univ, Set.subset_univ P, strongIn_self _⟩

theorem cl_mono (h : P ⊆ Q) : S.cl P ⊆ S.cl Q :=
  cl_subset (strongIn_cl S Q) (h.trans (subset_cl S Q))

theorem cl_eq_self (hD : S.StrongIn Set.univ D) : S.cl D = D :=
  (cl_subset hD subset_rfl).antisymm (subset_cl S D)

theorem cl_union_cl (P Q : Set Ω) : S.cl (S.cl P ∪ Q) = S.cl (P ∪ Q) :=
  (cl_subset (strongIn_cl S _) (Set.union_subset (cl_mono Set.subset_union_left)
    (Set.subset_union_right.trans (subset_cl S _)))).antisymm
    (cl_mono (Set.union_subset_union_left Q (subset_cl S P)))

theorem Good.coe_hull (hS : S.Good Set.univ) (F : Finset Ω) :
    (S.hull Set.univ F : Set Ω) = S.cl F :=
  (hS.hull_subset (strongIn_cl S _) (subset_cl S _)).antisymm
    (cl_subset (hS.strongIn_hull (Set.subset_univ _))
      (coe_subset.2 (hS.subset_hull (Set.subset_univ _))))

/-- The closure of `P` is the union of the hulls of the finite subsets of `P`. -/
theorem Good.mem_cl_iff (hS : S.Good Set.univ) {z : Ω} :
    z ∈ S.cl P ↔ ∃ F : Finset Ω, (F : Set Ω) ⊆ P ∧ z ∈ S.hull Set.univ F := by
  classical
  constructor
  · intro hz
    refine cl_subset (D := {z | ∃ F : Finset Ω, (F : Set Ω) ⊆ P ∧ z ∈ S.hull Set.univ F})
      (strongIn_of_forall_finset (Set.subset_univ _) fun T hT => ?_) (fun x hx => ?_) hz
    · choose! F hF hF' using fun x (hx : x ∈ (T : Set Ω)) => hT hx
      refine ⟨S.hull Set.univ (T.biUnion F), fun x hx => ⟨T.biUnion F, ?_, hx⟩, fun x hx => ?_,
        hS.strongIn_hull (Set.subset_univ _)⟩
      · rw [coe_biUnion]
        exact Set.iUnion₂_subset hF
      · exact hS.hull_mono (Set.subset_univ _) (subset_biUnion_of_mem F (mem_coe.1 hx)) (hF' x hx)
    · exact ⟨{x}, by simpa using hx, hS.subset_hull (Set.subset_univ _) (mem_singleton_self x)⟩
  · rintro ⟨F, hF, hz⟩
    exact hS.hull_subset (strongIn_cl S P) (hF.trans (subset_cl S P)) hz

/-- A finite subset of the closure of `P` is contained in the hull of a finite subset of `P`. -/
theorem Good.exists_subset_hull (hS : S.Good Set.univ) {T : Finset Ω} (hT : (T : Set Ω) ⊆ S.cl P) :
    ∃ F : Finset Ω, (F : Set Ω) ⊆ P ∧ T ⊆ S.hull Set.univ F := by
  classical
  choose! F hF hF' using fun x (hx : x ∈ (T : Set Ω)) => hS.mem_cl_iff.1 (hT hx)
  refine ⟨T.biUnion F, ?_, fun x hx => ?_⟩
  · rw [coe_biUnion]
    exact Set.iUnion₂_subset hF
  · exact hS.hull_mono (Set.subset_univ _) (subset_biUnion_of_mem F hx) (hF' x (mem_coe.2 hx))

/-! ### Independent sets -/

/-- The strong sets `A` and `B` are **independent** over `C`: we have `C = A ∩ B`, the set `A ∪ B`
is strong, there are no incidences between `A \ C` and `B \ C`, and every edge between these sets is
fully supported by `C`. -/
structure Ind (S : Str Ω) (C A B : Set Ω) : Prop where
  /-- The first set is strong. -/
  left : S.StrongIn Set.univ A
  /-- The second set is strong. -/
  right : S.StrongIn Set.univ B
  /-- The set `C` is the intersection. -/
  inter : A ∩ B = C
  /-- The union is strong. -/
  union : S.StrongIn Set.univ (A ∪ B)
  /-- Every incidence lies in one of the two sets. -/
  inc : ∀ x ∈ A ∪ B, ∀ l ∈ A ∪ B, S.I x l → (x ∈ A ∧ l ∈ A) ∨ (x ∈ B ∧ l ∈ B)
  /-- Every edge that lies in none of the two sets is fully supported by the intersection. -/
  adj : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → S.R x y → S.FullySupported C x y

theorem FullySupported.symm {x y : Ω} (h : S.FullySupported C x y) : S.FullySupported C y x :=
  fun i hi => (h i hi).imp fun _ hl => ⟨hl.1, hl.2.1, hl.2.2.2, hl.2.2.1⟩

namespace Ind

theorem subset_left (h : S.Ind C A B) : C ⊆ A := h.inter ▸ Set.inter_subset_left

theorem subset_right (h : S.Ind C A B) : C ⊆ B := h.inter ▸ Set.inter_subset_right

theorem base (h : S.Ind C A B) : S.StrongIn Set.univ C := h.inter ▸ h.left.inter h.right

theorem symm (h : S.Ind C A B) : S.Ind C B A :=
  ⟨h.right, h.left, by rw [Set.inter_comm, h.inter], by rw [Set.union_comm]; exact h.union,
    fun x hx l hl hxl => (h.inc x hx.symm l hl.symm hxl).symm,
    fun x hx hx' y hy hy' hxy => (h.adj y hy hy' x hx hx' (S.R_symm hxy)).symm⟩

theorem glued (hS : S.Good Set.univ) (h : S.Ind C A B) : S.Glued A B := by
  have hC : S.StrongIn Set.univ (A ∩ B) := h.left.inter h.right
  exact ⟨hS.mono h.left.closed, hS.mono h.right.closed,
    hC.mono h.left.closed Set.inter_subset_left, hC.mono h.right.closed Set.inter_subset_right,
    h.inc, by rw [h.inter]; exact h.adj⟩

/-- Independent sets remain independent if one of them is replaced by a strong subset that contains
the base. -/
theorem mono_left (hS : S.Good Set.univ) (h : S.Ind C A B) (hD : S.StrongIn Set.univ D)
    (hCD : C ⊆ D) (hDA : D ⊆ A) : S.Ind C D B := by
  have h₁ : D ∩ B = C := (h.inter ▸ Set.inter_subset_inter_left B hDA : D ∩ B ⊆ C).antisymm
    (Set.subset_inter hCD h.subset_right)
  have h₂ : S.StrongIn (B ∪ A) (B ∪ D) := (h.symm.glued hS).strongIn_union
    (hD.mono h.left.closed hDA) (h.symm.inter ▸ hCD)
  refine ⟨hD, h.right, h₁, ?_, fun x hx l hl hxl => ?_, fun x hx hx' y hy hy' hxy => ?_⟩
  · rw [Set.union_comm]
    exact (h.symm.union).trans h₂
  · have hsub := Set.union_subset_union_left B hDA
    rcases h.inc x (hsub hx) l (hsub hl) hxl with ⟨h₃, h₄⟩ | h₃
    · have key : ∀ z ∈ D ∪ B, z ∈ A → z ∈ D := fun z hz hzA =>
        hz.elim id fun hzB => hCD (h.inter ▸ ⟨hzA, hzB⟩)
      exact .inl ⟨key x hx h₃, key l hl h₄⟩
    · exact .inr h₃
  · exact h.adj x (hDA hx) hx' y hy (fun hyA => hy' (hCD (h.inter ▸ ⟨hyA, hy⟩))) hxy

theorem mono_right (hS : S.Good Set.univ) (h : S.Ind C A B) (hD : S.StrongIn Set.univ D)
    (hCD : C ⊆ D) (hDB : D ⊆ B) : S.Ind C A D :=
  (h.symm.mono_left hS hD hCD hDB).symm

/-- **Transitivity.** If `A` and `B` are independent over `C`, and `A ∪ B` and `D ⊇ B` are
independent over `B`, then `A` and `D` are independent over `C`. -/
theorem trans (h : S.Ind C A B) (h' : S.Ind B (A ∪ B) D) : S.Ind C A D := by
  have hBD := h'.subset_right
  have h₁ : ∀ x ∈ A, x ∈ D → x ∈ C := fun x hx hxD => by
    have : x ∈ B := h'.inter ▸ ⟨.inl hx, hxD⟩
    exact h.inter ▸ ⟨hx, this⟩
  have h₂ : A ∪ B ∪ D = A ∪ D := by
    rw [Set.union_assoc, Set.union_eq_self_of_subset_left hBD]
  refine ⟨h.left, h'.right, Set.Subset.antisymm (fun x hx => h₁ x hx.1 hx.2)
    (Set.subset_inter h.subset_left (h.subset_right.trans hBD)), h₂ ▸ h'.union,
    fun x hx l hl hxl => ?_, fun x hx hx' y hy hy' hxy => ?_⟩
  · rw [← h₂] at hx hl
    rcases h'.inc x hx l hl hxl with ⟨h₃, h₄⟩ | h₃
    · rcases h.inc x h₃ l h₄ hxl with h₅ | h₅
      exacts [.inl h₅, .inr ⟨hBD h₅.1, hBD h₅.2⟩]
    · exact .inr h₃
  · have hxB : x ∉ B := fun h => hx' (hBD h)
    by_cases hyB : y ∈ B
    · exact h.adj x hx hxB y hyB hy' hxy
    · intro i hi
      obtain ⟨l, hl, hli, hxl, hyl⟩ := h'.adj x (.inl hx) hx' y hy
        (fun h => h.elim hy' hyB) hxy i hi
      rcases h.inc x (.inl hx) l (.inr hl) hxl with h₃ | h₃
      · exact ⟨l, h.inter ▸ ⟨h₃.2, hl⟩, hli, hxl, hyl⟩
      · exact absurd h₃.1 hxB

end Ind

end Str

end P0111
