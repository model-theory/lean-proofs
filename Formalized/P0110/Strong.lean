module

public import Formalized.P0110.Submodular
public import Formalized.P0110.Sparse

/-!
# P0110: strong subsets, closure and rank

The theory of strong subsets of a good set `V`. This is a finite set in the class `𝒦`, or later the
whole generic structure.

* `P0110.PLS.Good.submodular`: submodularity for finite closed subsets of `V`.
* `P0110.PLS.Good.gain`: if a closed set `X` is not contained in the strong set `A`, then
  `δ (X ∩ A) < δ X`.
* `P0110.PLS.Good.strongIn_trans`, `P0110.PLS.Good.strongIn_inter`: strong subsets of strong subsets
  are strong, and intersections of strong subsets are strong.
* `P0110.PLS.Good.cl_spec`, `P0110.PLS.Good.rk_le`: every finite set is contained in a least strong
  set, its closure, and the closure has the least predimension among all closed sets that contain
  the given set.
* `P0110.PLS.Good.rk_submodular`: the rank is submodular.
* `P0110.PLS.inK_of_cover`: a criterion for a union of three sets in `𝒦` to be in `𝒦`.
-/

@[expose] public section

namespace P0110

open Finset

namespace PLS

variable {Ω : Type*} {S : PLS Ω}

theorem Sparse.mono_const {c c' : ℕ} {V : Finset Ω} (h : S.Sparse c V) (hc : c ≤ c') :
    S.Sparse c' V := fun F hF hl => (h F hF hl).trans (Nat.mul_le_mul_right _ hc)

/-! ### The class `𝒦` -/

/-- A closed subset of a structure in `𝒦` belongs to `𝒦`. -/
theorem InK.of_closedIn {V X : Finset Ω} (hV : S.InK V) (hX : S.ClosedIn V X) : S.InK X :=
  ⟨hV.1.mono (coe_subset.1 hX.subset), fun _ hY => hV.2 _ (hY.trans hX)⟩

theorem InK.δ_nonneg {V : Finset Ω} (hV : S.InK V) : 0 ≤ S.δ V := (hV.2 V (closedIn_self V)).1

theorem InK.card_lt {V : Finset Ω} (hV : S.InK V) : #V < 3 ^ (S.δ V).toNat :=
  (hV.2 V (closedIn_self V)).2

theorem InK.δ_pos {V : Finset Ω} (hV : S.InK V) (h : V.Nonempty) : 0 < S.δ V := by
  refine lt_of_le_of_ne hV.δ_nonneg fun h0 => ?_
  have h₁ := hV.card_lt
  rw [← h0, Int.toNat_zero, pow_zero] at h₁
  have := card_pos.2 h
  omega

/-- Every set is strong in itself. -/
theorem strongIn_self (V : Finset Ω) : S.StrongIn V V :=
  ⟨closedIn_self V, fun _ hX h => absurd (coe_subset.1 hX.subset) (not_subset_of_ssubset h)⟩

/-- A structure in `𝒦` is good. -/
theorem InK.good {V : Finset Ω} (hV : S.InK V) : S.Good V :=
  ⟨fun _ hX => hV.of_closedIn hX, fun _ hX => ⟨V, coe_subset.1 hX, strongIn_self V⟩⟩

theorem StrongIn.subset {V : Set Ω} {A : Finset Ω} (hA : S.StrongIn V A) : (A : Set Ω) ⊆ V :=
  hA.1.subset

variable {V : Set Ω} {A B X Y : Finset Ω}

/-- The predimension of a set that contains a strong set. -/
theorem StrongIn.δ_le (hA : S.StrongIn V A) (hX : S.ClosedIn V X) (h : A ⊆ X) : S.δ A ≤ S.δ X := by
  rcases h.eq_or_ssubset with rfl | h
  exacts [le_rfl, (hA.2 X hX h).le]

namespace Good

theorem strongIn_empty (hV : S.Good V) : S.StrongIn V ∅ :=
  ⟨closedIn_empty V, fun X hX h => by
    rw [δ_empty]
    exact (hV.inK X hX).δ_pos (empty_ssubset.1 h)⟩

variable [DecidableEq Ω]

/-- Submodularity for finite closed subsets of a good set. -/
theorem submodular (hV : S.Good V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) :
    ∃ Z, X ∪ Y ⊆ Z ∧ S.ClosedIn V Z ∧
      S.δ Z + S.δ (X ∩ Y) + #(cross S.I X Y) ≤ S.δ X + S.δ Y ∧
      (S.δ Z + S.δ (X ∩ Y) = S.δ X + S.δ Y → cross S.I X Y = ∅ ∧
        (∀ x ∈ X \ Y, ∀ y ∈ Y \ X, S.Adj x y → ∃ l ∈ X ∩ Y, S.I x l ∧ S.I y l) ∧
        ∀ z ∈ Z \ (X ∪ Y), S.Neutral Z z) := by
  obtain ⟨B, hB, hBV⟩ := hV.exists_strong (X ∪ Y)
    (by rw [coe_union]; exact Set.union_subset hX.subset hY.subset)
  have hBK := hV.inK B hBV.1
  obtain ⟨Z, h₁, h₂, h₃⟩ := PLS.submodular (hBK.1.mono_const (by norm_num : 3 ≤ 9))
    (hX.mono hBV.subset (coe_subset.2 (subset_union_left.trans hB)))
    (hY.mono hBV.subset (coe_subset.2 (subset_union_right.trans hB)))
  exact ⟨Z, h₁, h₂.trans hBV.1, h₃⟩

/-- If a closed set `X` is not contained in the strong set `A`, then its predimension is larger than
that of `X ∩ A`. -/
theorem gain (hV : S.Good V) (hA : S.StrongIn V A) (hX : S.ClosedIn V X) (h : ¬ X ⊆ A) :
    S.δ (X ∩ A) + 1 + #(cross S.I X A) ≤ S.δ X := by
  obtain ⟨Z, h₁, h₂, h₃, -⟩ := hV.submodular hX hA.1
  have := hA.2 Z h₂ ⟨subset_union_right.trans h₁, fun h' =>
    h (subset_union_left.trans (h₁.trans h'))⟩
  omega

theorem δ_inter_le (hV : S.Good V) (hA : S.StrongIn V A) (hX : S.ClosedIn V X) :
    S.δ (X ∩ A) ≤ S.δ X := by
  by_cases h : X ⊆ A
  · rw [inter_eq_left.2 h]
  · have := hV.gain hA hX h
    omega

/-- The trace of a strong set on a closed set is strong in the closed set. -/
theorem strongIn_inter_closed (hV : S.Good V) (hA : S.StrongIn V A) (hX : S.ClosedIn V X) :
    S.StrongIn X (X ∩ A) := by
  refine ⟨by rw [inter_comm]; exact hA.1.inter_right hX.subset, fun Y hY h => ?_⟩
  have hYX : Y ⊆ X := coe_subset.1 hY.subset
  have he : Y ∩ A = X ∩ A := (inter_subset_inter_right hYX).antisymm
    (subset_inter h.1 inter_subset_right)
  have := hV.gain hA (hY.trans hX) fun h' => h.2 (subset_inter hYX h')
  rw [he] at this
  omega

/-- A strong subset of a strong subset is strong. -/
theorem strongIn_trans (hV : S.Good V) (hB : S.StrongIn V B) (hA : S.StrongIn B A) :
    S.StrongIn V A := by
  refine ⟨hA.1.trans hB.1, fun X hX h => ?_⟩
  by_cases hXB : X ⊆ B
  · exact hA.2 X (hX.mono hB.subset (coe_subset.2 hXB)) h
  · have h₁ := hV.gain hB hX hXB
    have h₂ := hA.δ_le (X := X ∩ B) (hX.inter_right hB.subset)
      (subset_inter h.1 (coe_subset.1 hA.subset))
    omega

/-- The intersection of two strong subsets is strong. -/
theorem strongIn_inter (hV : S.Good V) (hA : S.StrongIn V A) (hB : S.StrongIn V B) :
    S.StrongIn V (A ∩ B) := by
  rw [inter_comm]
  exact hV.strongIn_trans hB (hV.strongIn_inter_closed hA hB.1)

/-- For a subset of a strong set `B` it does not matter whether strongness is considered in `B` or
in the whole structure. -/
theorem strongIn_iff (hV : S.Good V) (hB : S.StrongIn V B) (hAB : A ⊆ B) :
    S.StrongIn B A ↔ S.StrongIn V A := by
  refine ⟨hV.strongIn_trans hB, fun hA => ?_⟩
  have := hV.strongIn_inter_closed hA hB.1
  rwa [inter_eq_right.2 hAB] at this

/-! ### The closure -/

/-- The closure of a finite set is the least strong set that contains it. -/
theorem cl_spec (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) :
    X ⊆ S.cl V X ∧ S.StrongIn V (S.cl V X) ∧
      ∀ B, X ⊆ B → S.StrongIn V B → S.cl V X ⊆ B := by
  classical
  have h : ∃ A, X ⊆ A ∧ S.StrongIn V A ∧ ∀ B, X ⊆ B → S.StrongIn V B → A ⊆ B := by
    have hex : ∃ n, ∃ A, X ⊆ A ∧ S.StrongIn V A ∧ #A = n := by
      obtain ⟨A, h₁, h₂⟩ := hV.exists_strong X hX
      exact ⟨_, A, h₁, h₂, rfl⟩
    obtain ⟨A, h₁, h₂, h₃⟩ := Nat.find_spec hex
    refine ⟨A, h₁, h₂, fun B hB hB' => ?_⟩
    have := Nat.find_min' hex ⟨A ∩ B, subset_inter h₁ hB, hV.strongIn_inter h₂ hB', rfl⟩
    rw [← eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := B)) (h₃.le.trans this)]
    exact inter_subset_right
  rw [cl, dite_eq_left h]
  exact h.choose_spec

theorem subset_cl (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : X ⊆ S.cl V X := (hV.cl_spec hX).1

theorem strongIn_cl (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : S.StrongIn V (S.cl V X) :=
  (hV.cl_spec hX).2.1

theorem cl_subset (hV : S.Good V) (hA : S.StrongIn V A) (hX : X ⊆ A) : S.cl V X ⊆ A :=
  (hV.cl_spec ((coe_subset.2 hX).trans hA.subset)).2.2 A hX hA

theorem cl_eq (hV : S.Good V) (hA : S.StrongIn V A) : S.cl V A = A :=
  (hV.cl_subset hA subset_rfl).antisymm (hV.subset_cl hA.subset)

theorem cl_mono (hV : S.Good V) (hY : (Y : Set Ω) ⊆ V) (h : X ⊆ Y) : S.cl V X ⊆ S.cl V Y :=
  hV.cl_subset (hV.strongIn_cl hY) (h.trans (hV.subset_cl hY))

/-- The closure of `X ∪ Y` does not change if `X` is replaced by its closure. -/
theorem cl_cl_union (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) (hY : (Y : Set Ω) ⊆ V) :
    S.cl V (S.cl V X ∪ Y) = S.cl V (X ∪ Y) := by
  have hXY : ((X ∪ Y : Finset Ω) : Set Ω) ⊆ V := by
    rw [coe_union]; exact Set.union_subset hX hY
  have hXY' : ((S.cl V X ∪ Y : Finset Ω) : Set Ω) ⊆ V := by
    rw [coe_union]; exact Set.union_subset (hV.strongIn_cl hX).subset hY
  refine (hV.cl_subset (hV.strongIn_cl hXY) (union_subset ?_ ?_)).antisymm
    (hV.cl_mono hXY' (union_subset_union (hV.subset_cl hX) subset_rfl))
  · exact hV.cl_mono hXY subset_union_left
  · exact subset_union_right.trans (hV.subset_cl hXY)

/-- Among the closed sets that contain `X`, the closure of `X` has the least predimension. -/
theorem rk_le (hV : S.Good V) (hY : S.ClosedIn V Y) (hX : X ⊆ Y) : S.rk V X ≤ S.δ Y := by
  classical
  have hXV : (X : Set Ω) ⊆ V := (coe_subset.2 hX).trans hY.subset
  obtain ⟨h₁, h₂, h₃⟩ := hV.cl_spec hXV
  rw [rk]
  set C := S.cl V X
  -- the closed subsets of the closure that contain `X`
  set 𝓕 := C.powerset.filter fun Z => X ⊆ Z ∧ S.ClosedIn V Z with h𝓕
  have hC : C ∈ 𝓕 := mem_filter.2 ⟨mem_powerset_self C, h₁, h₂.1⟩
  obtain ⟨Z₀, hZ₀, hmin⟩ := exists_min_image 𝓕 S.δ ⟨C, hC⟩
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image (𝓕.filter fun Z => S.δ Z = S.δ Z₀) card
    ⟨Z₀, mem_filter.2 ⟨hZ₀, rfl⟩⟩
  obtain ⟨hZ, hZδ⟩ := mem_filter.1 hZ
  obtain ⟨hZC, hXZ, hZV⟩ := mem_filter.1 hZ
  have hZs : S.StrongIn C Z := by
    refine ⟨hZV.mono h₂.subset (coe_subset.2 (mem_powerset.1 hZC)), fun W hW hZW => ?_⟩
    have hW' : W ∈ 𝓕 := mem_filter.2 ⟨mem_powerset.2 (coe_subset.1 hW.subset), hXZ.trans hZW.1,
      hW.trans h₂.1⟩
    refine lt_of_le_of_ne (hZδ ▸ hmin W hW') fun he => ?_
    have := hmax W (mem_filter.2 ⟨hW', he ▸ hZδ⟩)
    exact absurd (card_lt_card hZW) (not_lt.2 this)
  have hCZ : Z = C := (mem_powerset.1 hZC).antisymm (h₃ Z hXZ (hV.strongIn_trans h₂ hZs))
  have hYC : Y ∩ C ∈ 𝓕 :=
    mem_filter.2 ⟨mem_powerset.2 inter_subset_right, subset_inter hX h₁, hY.inter h₂.1⟩
  rw [← hCZ, hZδ]
  exact (hmin _ hYC).trans (hV.δ_inter_le h₂ hY)

/-! ### The rank -/

theorem rk_eq (hV : S.Good V) (hA : S.StrongIn V A) : S.rk V A = S.δ A := by rw [rk, hV.cl_eq hA]

theorem inK_cl (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : S.InK (S.cl V X) :=
  hV.inK _ (hV.strongIn_cl hX).1

theorem rk_nonneg (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : 0 ≤ S.rk V X := (hV.inK_cl hX).δ_nonneg

theorem rk_mono (hV : S.Good V) (hY : (Y : Set Ω) ⊆ V) (h : X ⊆ Y) : S.rk V X ≤ S.rk V Y :=
  hV.rk_le (hV.strongIn_cl hY).1 (h.trans (hV.subset_cl hY))

@[simp]
theorem rk_empty (hV : S.Good V) : S.rk V ∅ = 0 := by rw [hV.rk_eq hV.strongIn_empty, δ_empty]

/-- The rank is submodular. -/
theorem rk_submodular (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) (hY : (Y : Set Ω) ⊆ V) :
    S.rk V (X ∪ Y) + S.rk V (X ∩ Y) ≤ S.rk V X + S.rk V Y := by
  have h₁ := (hV.strongIn_cl hX).1
  have h₂ := (hV.strongIn_cl hY).1
  obtain ⟨Z, hZ, hZV, h, -⟩ := hV.submodular h₁ h₂
  have h₃ := hV.rk_le hZV ((union_subset_union (hV.subset_cl hX) (hV.subset_cl hY)).trans hZ)
  have h₄ := hV.rk_le (h₁.inter h₂) (inter_subset_inter (hV.subset_cl hX) (hV.subset_cl hY))
  simp only [rk] at h₃ h₄ ⊢
  omega

/-- The rank of `X ∪ Y` does not change if `X` is replaced by its closure. -/
theorem rk_cl_union (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) (hY : (Y : Set Ω) ⊆ V) :
    S.rk V (S.cl V X ∪ Y) = S.rk V (X ∪ Y) := by rw [rk, rk, hV.cl_cl_union hX hY]

theorem rk_le_card (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : S.rk V X ≤ 200 * #X := by
  induction X using Finset.induction_on with
  | empty => simp [hV]
  | insert x X hx ih =>
    rw [coe_insert, Set.insert_subset_iff] at hX
    have h₁ := hV.rk_le (closedIn_singleton hX.1) (subset_refl {x})
    have h₂ := hV.rk_submodular (X := {x}) (Y := X) (by simpa using hX.1) hX.2
    have h₃ := hV.rk_nonneg (X := {x} ∩ X) ((coe_subset.2 inter_subset_right).trans hX.2)
    have h₄ : weight (S.kind x) ≤ 200 := by cases S.kind x <;> simp [weight]
    rw [δ_singleton] at h₁
    rw [singleton_union] at h₂
    rw [card_insert_of_notMem hx]
    push_cast
    linarith [ih hX.2]

theorem card_cl_lt (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) :
    #(S.cl V X) < 3 ^ (200 * #X) := by
  refine (hV.inK_cl hX).card_lt.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  have := hV.rk_le_card hX
  rw [rk] at this
  omega

end Good

/-! ### A criterion -/

section Cover

variable [DecidableEq Ω] {U₁ U₂ U₃ : Finset Ω}

/-- Let `U` be the union of three closed subsets in `𝒦`. If for each of them the predimension of
every closed set `X` that is not contained in it is larger than that of its trace, then `U` belongs
to `𝒦`, and the three subsets are strong in `U`. -/
theorem inK_of_cover
    (c₁ : S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) U₁) (c₂ : S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) U₂)
    (c₃ : S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) U₃) (k₁ : S.InK U₁) (k₂ : S.InK U₂) (k₃ : S.InK U₃)
    (g₁ : ∀ X, S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) X → ¬ X ⊆ U₁ → S.δ (X ∩ U₁) < S.δ X)
    (g₂ : ∀ X, S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) X → ¬ X ⊆ U₂ → S.δ (X ∩ U₂) < S.δ X)
    (g₃ : ∀ X, S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) X → ¬ X ⊆ U₃ → S.δ (X ∩ U₃) < S.δ X) :
    S.InK (U₁ ∪ U₂ ∪ U₃) ∧ S.StrongIn ↑(U₁ ∪ U₂ ∪ U₃) U₁ ∧
      S.StrongIn ↑(U₁ ∪ U₂ ∪ U₃) U₂ ∧ S.StrongIn ↑(U₁ ∪ U₂ ∪ U₃) U₃ := by
  set U := U₁ ∪ U₂ ∪ U₃ with hU
  have hstrong {W : Finset Ω} (c : S.ClosedIn U W)
      (g : ∀ X, S.ClosedIn U X → ¬ X ⊆ W → S.δ (X ∩ W) < S.δ X) : S.StrongIn U W := by
    refine ⟨c, fun X hX h => ?_⟩
    have := g X hX h.2
    rwa [inter_eq_right.2 h.1] at this
  have h0 : ∀ X, S.ClosedIn U X → 0 ≤ S.δ X := by
    intro X hX
    have h := (k₁.2 _ (hX.inter_right c₁.subset)).1
    by_cases h' : X ⊆ U₁
    · rwa [inter_eq_left.2 h'] at h
    · exact h.trans (g₁ X hX h').le
  have hsp : S.Sparse 3 U := (sparse_union c₁ c₂ c₃ k₁.1 k₂.1 k₃.1).improve h0
  refine ⟨⟨hsp, fun X hX => ⟨h0 X hX, ?_⟩⟩, hstrong c₁ g₁, hstrong c₂ g₂, hstrong c₃ g₃⟩
  by_cases h : X ⊆ U₁ ∨ X ⊆ U₂ ∨ X ⊆ U₃
  · rcases h with h | h | h
    exacts [(k₁.2 X (hX.mono c₁.subset (coe_subset.2 h))).2,
      (k₂.2 X (hX.mono c₂.subset (coe_subset.2 h))).2,
      (k₃.2 X (hX.mono c₃.subset (coe_subset.2 h))).2]
  push Not at h
  have hpos : 0 < S.δ X := (k₁.2 _ (hX.inter_right c₁.subset)).1.trans_lt (g₁ X hX h.1)
  obtain ⟨n, hn⟩ : ∃ n, (S.δ X).toNat = n + 1 := ⟨(S.δ X).toNat - 1, by omega⟩
  have hbound {W : Finset Ω} (c : S.ClosedIn U W) (k : S.InK W)
      (g : S.δ (X ∩ W) < S.δ X) : #(X ∩ W) + 1 ≤ 3 ^ n :=
    (k.2 _ (hX.inter_right c.subset)).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h₁ := hbound c₁ k₁ (g₁ X hX h.1)
  have h₂ := hbound c₂ k₂ (g₂ X hX h.2.1)
  have h₃ := hbound c₃ k₃ (g₃ X hX h.2.2)
  have hcard : #X ≤ #(X ∩ U₁) + #(X ∩ U₂) + #(X ∩ U₃) := by
    have hXU : X = (X ∩ U₁ ∪ X ∩ U₂) ∪ X ∩ U₃ := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left]
      exact (inter_eq_left.2 (coe_subset.1 hX.subset)).symm
    calc #X = #((X ∩ U₁ ∪ X ∩ U₂) ∪ X ∩ U₃) := congrArg card hXU
      _ ≤ #(X ∩ U₁ ∪ X ∩ U₂) + #(X ∩ U₃) := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  rw [hn, pow_succ]
  omega

end Cover

end PLS

end P0110
