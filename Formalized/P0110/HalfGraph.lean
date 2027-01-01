module

public import Formalized.P0110.Simple
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Mathlib.Data.Set.Finite.Lattice

/-!
# P0110: half graphs, and the failure of stable forking

Let `S` be a rich structure. We find points of `S` whose dependence is not witnessed by any stable
formula.

* `P0110.Rich.divides_adjFormula`: if `b` is a strong point of the kind `q`, then the formula
  `R(x, b)` divides over the empty set. Indeed, `S` contains infinitely many points of the kind `q`
  whose finite sets are all strong (`P0110.Rich.exists_infinite_strongIn`), and a point is adjacent
  to at most `100` of them (`P0110.Rich.not_forall_R`).
* `P0110.halfGraph`: the half graph on a line. Its elements are the line and the points
  `p 0, p 1, …` and `q 0, q 1, …`, which all lie on the line, and `p i` is adjacent to `q j` if and
  only if `i < j`. The finite subsets that contain the line belong to the class `𝒦`, and their
  closed subsets are strong.
* `P0110.Rich.exists_halfGraph`: so `S` contains arbitrarily large half graphs in which the points
  `p i` and `q j` form a strong edge if `i < j`, and are independent if `j ≤ i`.
* `P0110.Rich.hasOrderProperty`: let `a` and `b` be the points of a strong edge. A formula
  `φ(x; b)` that is satisfied by `a` and forks over the empty set holds for the pair `p i, q j` if
  and only if `i < j`. So it has the order property, that is, it is not stable.
-/

@[expose] public section

namespace P0110

open Finset FirstOrder PLS

namespace PLS

variable {Ω : Type*} {S : PLS Ω}

/-! ### Sets of points -/

/-- The predimension of a set without lines. -/
theorem δ_of_points {W : Finset Ω} (h : ∀ u ∈ W, S.kind u ≠ .line) :
    S.δ W = 101 * #W - #(pairs S.R W) := by
  have h₁ : pairs S.I W = ∅ := by
    ext e
    simp only [mem_pairs, notMem_empty, iff_false]
    exact fun he => h _ he.1.2 (S.I_right he.2)
  have h₂ : S.tris W = ∅ := by
    ext t
    simp only [mem_tris, notMem_empty, iff_false]
    exact fun ht => h _ ht.1.2.2 (S.I_right ht.2.2.1)
  rw [δ, h₁, h₂, sum_congr rfl fun x hx => weight_of_ne (h x hx)]
  simp [mul_comm]

/-- The predimension of a set of points of the kind `q`. -/
theorem δ_of_kind_q {W : Finset Ω} (h : ∀ u ∈ W, S.kind u = .q) : S.δ W = 101 * #W := by
  have h₁ : pairs S.R W = ∅ := by
    ext e
    simp only [mem_pairs, notMem_empty, iff_false]
    exact fun he => by simpa [h _ he.1.1] using S.R_left he.2
  rw [δ_of_points fun u hu => by simp [h u hu], h₁, card_empty, Nat.cast_zero, sub_zero]

/-- Every set of points of the kind `q` is closed in every set of such points. -/
theorem closedIn_of_kind_q {V : Set Ω} (h : ∀ u ∈ V, S.kind u = .q) {W : Finset Ω}
    (hW : (W : Set Ω) ⊆ V) : S.ClosedIn V W :=
  ⟨hW, fun l hl _ _ _ _ _ _ h' _ => absurd (S.I_right h') (by simp [h l hl]),
    fun _ _ l hl _ _ _ h' _ => absurd (S.I_right h') (by simp [h l (hW hl)])⟩

/-- Every subset of a finite set of points of the kind `q` is strong in it. -/
theorem strongIn_of_kind_q {V W : Finset Ω} (h : ∀ u ∈ V, S.kind u = .q) (hW : W ⊆ V) :
    S.StrongIn V W := by
  refine ⟨closedIn_of_kind_q h (coe_subset.2 hW), fun X hX hWX => ?_⟩
  rw [δ_of_kind_q fun u hu => h u (hW hu), δ_of_kind_q fun u hu => h u (hX.subset hu)]
  have := card_lt_card hWX
  omega

/-- A finite set of points of the kind `q` belongs to the class `𝒦`. -/
theorem inK_of_kind_q {V : Finset Ω} (h : ∀ u ∈ V, S.kind u = .q) : S.InK V := by
  refine ⟨fun F hF hl => ?_, fun X hX => ?_⟩
  · have : F = ∅ := eq_empty_of_forall_notMem fun l hl' => by simpa [h l (hF hl')] using hl l hl'
    simp [this, thru]
  · rw [δ_of_kind_q fun u hu => h u (hX.subset hu)]
    refine ⟨by positivity, (Nat.lt_pow_self (by norm_num)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (?_ : #X ≤ _))⟩
    omega

end PLS

/-! ### A half graph on a line -/

/-- The elements of a half graph on a line: points `p 0, p 1, …`, points `q 0, q 1, …`, and one
line. -/
inductive HalfGraph
  /-- The points of the kind `p`. -/
  | p (i : ℕ)
  /-- The points of the kind `q`. -/
  | q (j : ℕ)
  /-- The line. -/
  | line
  deriving DecidableEq

/-- The **half graph on a line**: all points `p i` and `q j` lie on the line, and `p i` is adjacent
to `q j` if and only if `i < j`. -/
def halfGraph : PLS HalfGraph where
  kind
    | .p _ => .p
    | .q _ => .q
    | .line => .line
  I u l := u ≠ .line ∧ l = .line
  R u v := ∃ i j, i < j ∧ u = .p i ∧ v = .q j
  I_left := by rintro (_ | _ | _) l ⟨h, -⟩ <;> simp_all
  I_right := by rintro u l ⟨-, rfl⟩; rfl
  R_left := by rintro u v ⟨i, j, -, rfl, rfl⟩; rfl
  R_right := by rintro u v ⟨i, j, -, rfl, rfl⟩; rfl

namespace halfGraph

open PLS

variable {i j : ℕ} {V : Set HalfGraph} {X : Finset HalfGraph}

theorem R_iff : halfGraph.R (.p i) (.q j) ↔ i < j :=
  ⟨by rintro ⟨i', j', h, e₁, e₂⟩; cases e₁; cases e₂; exact h, fun h => ⟨i, j, h, rfl, rfl⟩⟩

theorem adj_iff {u v : HalfGraph} : halfGraph.Adj u v ↔
    ∃ i j, i < j ∧ (u = .p i ∧ v = .q j ∨ v = .p i ∧ u = .q j) := by
  constructor
  · rintro (⟨i, j, h, h₁, h₂⟩ | ⟨i, j, h, h₁, h₂⟩)
    exacts [⟨i, j, h, .inl ⟨h₁, h₂⟩⟩, ⟨i, j, h, .inr ⟨h₁, h₂⟩⟩]
  · rintro ⟨i, j, h, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    exacts [.inl ⟨i, j, h, h₁, h₂⟩, .inr ⟨i, j, h, h₁, h₂⟩]

/-- The predimension of a set that contains the line. -/
theorem δ_of_line_mem (h : .line ∈ X) : halfGraph.δ X = 199 + #X := by
  have hW : ∀ u ∈ X.erase .line, halfGraph.kind u ≠ .line := by
    rintro (_ | _ | _) hu
    · simp [halfGraph]
    · simp [halfGraph]
    · simp at hu
  have hp : halfGraph.ptsOn (X.erase .line) .line = X.erase .line := by
    ext u
    simp only [mem_ptsOn, mem_erase, and_iff_left_iff_imp]
    exact fun hu => ⟨hu.1, rfl⟩
  have h₁ := δ_insert_line (S := halfGraph) (notMem_erase .line X) rfl
  rw [insert_erase h, hp, δ_of_points hW] at h₁
  have h₂ := card_erase_add_one h
  omega

/-- The predimension of a closed set that does not contain the line. -/
theorem δ_of_line_notMem (hV : .line ∈ V) (hX : halfGraph.ClosedIn V X) (h : .line ∉ X) :
    #X = 2 ∧ halfGraph.δ X = 201 ∨ #X ≤ 1 ∧ halfGraph.δ X = 101 * #X := by
  have hpt : ∀ u ∈ X, u ≠ .line := fun u hu => ne_of_mem_of_not_mem hu h
  have hadj : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → halfGraph.Adj u v := fun u hu v hv huv =>
    by_contra fun ha => h (hX.line .line hV u hu v hv huv ha ⟨hpt u hu, rfl⟩ ⟨hpt v hv, rfl⟩)
  have hk : ∀ u ∈ X, halfGraph.kind u ≠ .line := by
    rintro (_ | _ | _) hu
    exacts [by simp [halfGraph], by simp [halfGraph], absurd hu h]
  rw [δ_of_points hk]
  by_cases hex : ∃ i j, i < j ∧ .p i ∈ X ∧ .q j ∈ X
  · obtain ⟨i, j, hij, hi, hj⟩ := hex
    have hX' : X = {.p i, .q j} := by
      ext u
      rw [mem_insert, mem_singleton]
      refine ⟨fun hu => by_contra fun hne => ?_, ?_⟩
      · rw [not_or] at hne
        rcases u with i' | j' | _
        · exact (hadj _ hu _ hi hne.1).kind_ne rfl
        · exact (hadj _ hu _ hj hne.2).kind_ne rfl
        · exact h hu
      · rintro (rfl | rfl)
        exacts [hi, hj]
    have hp : pairs halfGraph.R X = {(.p i, .q j)} := by
      ext ⟨u, v⟩
      simp only [mem_pairs, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, i', j', -, rfl, rfl⟩
        simpa [hX'] using And.intro hu hv
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hi, hj⟩, i, j, hij, rfl, rfl⟩
    refine .inl ⟨by rw [hX', card_pair (by simp)], ?_⟩
    rw [hp, hX', card_pair (by simp), card_singleton]
    norm_num
  · refine .inr ⟨card_le_one.2 fun u hu v hv => by_contra fun huv => hex ?_, ?_⟩
    · obtain ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_iff.1 (hadj u hu v hv huv)
      exacts [⟨i, j, hij, hu, hv⟩, ⟨i, j, hij, hv, hu⟩]
    · have hp : pairs halfGraph.R X = ∅ := by
        ext ⟨u, v⟩
        simp only [mem_pairs, notMem_empty, iff_false]
        rintro ⟨⟨hu, hv⟩, i, j, hij, rfl, rfl⟩
        exact hex ⟨i, j, hij, hu, hv⟩
      simp [hp]

/-- Every closed subset of a set that contains the line is strong in it. -/
theorem strongIn (hV : .line ∈ V) (hX : halfGraph.ClosedIn V X) : halfGraph.StrongIn V X := by
  refine ⟨hX, fun Y hY hXY => ?_⟩
  have h₁ := card_lt_card hXY
  by_cases hl : .line ∈ X
  · rw [δ_of_line_mem hl, δ_of_line_mem (hXY.1 hl)]
    omega
  · have h₂ := δ_of_line_notMem hV hX hl
    by_cases hl' : .line ∈ Y
    · rw [δ_of_line_mem hl']
      omega
    · have h₃ := δ_of_line_notMem hV hY hl'
      omega

/-- Every finite set that contains the line belongs to the class `𝒦`. -/
theorem inK (hX : .line ∈ X) : halfGraph.InK X := by
  refine ⟨fun F hF hl => ?_, fun Y hY => ?_⟩
  · refine (sum_eq_zero fun u _ => ?_).trans_le (Nat.zero_le _)
    refine Nat.sub_eq_zero_of_le (card_le_one.2 fun l hl' l' hl'' => ?_)
    rw [mem_thru] at hl' hl''
    exact hl'.2.2.trans hl''.2.2.symm
  · have h : (#Y : ℤ) ≤ halfGraph.δ Y := by
      by_cases hl : .line ∈ Y
      · rw [δ_of_line_mem hl]
        omega
      · have := δ_of_line_notMem hX hY hl
        omega
    refine ⟨by omega, (Nat.lt_pow_self (by norm_num)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (?_ : #Y ≤ _))⟩
    omega

/-- An edge is closed. -/
theorem closedIn_edge (h : i < j) (hi : .p i ∈ V) (hj : .q j ∈ V) :
    halfGraph.ClosedIn V {.p i, .q j} := by
  refine ⟨by simp [Set.insert_subset_iff, hi, hj], fun l _ u hu v hv huv ha _ _ => ?_,
    fun u _ l hl _ _ _ hul _ => ?_⟩
  · refine absurd (adj_iff.2 ⟨i, j, h, ?_⟩) ha
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  · simp [hul.2] at hl

/-- A set that contains the line is closed. -/
theorem closedIn_of_line_mem (hX : (X : Set HalfGraph) ⊆ V) (h : .line ∈ X) :
    halfGraph.ClosedIn V X :=
  ⟨hX, fun _ _ _ _ _ _ _ _ h' _ => h'.2 ▸ h,
    fun _ _ _ _ _ _ hll h₁ h₂ => absurd (h₁.2.trans h₂.2.symm) hll⟩

end halfGraph

/-! ### Independent points of the kind `q` -/

section Rich

variable {S : PLS ℕ} (hS : Rich S)

include hS

/-- A finite strong set of points of the kind `q` can be extended by another such point. -/
theorem Rich.exists_insert_strongIn {B : Finset ℕ} (hB : S.StrongIn Set.univ B)
    (hq : ∀ u ∈ B, S.kind u = .q) :
    ∃ y ∉ B, S.kind y = .q ∧ S.StrongIn Set.univ (insert y B) := by
  -- the structure on `ℕ` that consists of points of the kind `q` only
  let S' : PLS ℕ := ⟨fun _ => .q, fun _ _ => False, fun _ _ => False, fun h => h.elim,
    fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
  have hS' : ∀ (V : Finset ℕ), ∀ u ∈ V, S'.kind u = .q := fun _ _ _ => rfl
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset B
  have hid : IsoOn S' S id (B : Set ℕ) := by
    refine ⟨Set.injOn_id _, hq, fun u hu v hv => ?_, fun u hu v hv => ?_⟩
    · exact iff_of_false (fun h => by simpa [hq v hv] using S.I_right h) id
    · exact iff_of_false (fun h => by simpa [hq u hu] using S.R_left h) id
  obtain ⟨h, hh, hhB, hs⟩ := hS.extend' (inK_of_kind_q (hS' (insert y B)))
    (strongIn_of_kind_q (hS' (insert y B)) (subset_insert y B)) hid (by rwa [image_id])
  have himage : B.image h = B := (image_congr hhB).trans image_id
  refine ⟨h y, fun hyB => hy ?_, hh.kind y (by simp), by rwa [image_insert, himage] at hs⟩
  have : h y = h (h y) := (hhB _ hyB).symm
  rwa [hh.injOn (by simp) (by simp [hyB]) this]

/-- There is an infinite set of points of the kind `q` whose finite subsets are all strong. -/
theorem Rich.exists_infinite_strongIn : ∃ U : Set ℕ, U.Infinite ∧ (∀ u ∈ U, S.kind u = .q) ∧
    ∀ B : Finset ℕ, (B : Set ℕ) ⊆ U → S.StrongIn Set.univ B := by
  let 𝓕 := {B : Finset ℕ // S.StrongIn Set.univ B ∧ ∀ u ∈ B, S.kind u = .q}
  have : Nonempty 𝓕 := ⟨∅, hS.good.strongIn_empty, by simp⟩
  have : NoMaxOrder 𝓕 := ⟨fun ⟨B, hB, hq⟩ => by
    obtain ⟨y, hy, hyq, hs⟩ := hS.exists_insert_strongIn hB hq
    exact ⟨⟨insert y B, hs, by simpa [hyq] using hq⟩, ssubset_insert hy⟩⟩
  obtain ⟨f, hf⟩ := Nat.exists_strictMono 𝓕
  refine ⟨⋃ n, ((f n).1 : Set ℕ), fun hfin => ?_, ?_, fun B hB => ?_⟩
  · have hcard : StrictMono fun n => #(f n).1 := fun m n hmn => card_lt_card (hf hmn)
    have h₁ := hcard.le_apply (x := #hfin.toFinset + 1)
    have h₂ : #(f (#hfin.toFinset + 1)).1 ≤ #hfin.toFinset :=
      card_le_card fun x hx => hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨_, hx⟩)
    omega
  · intro u hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hu
    exact (f n).2.2 u hn
  · obtain ⟨n, hn⟩ := Directed.exists_mem_subset_of_finset_subset_biUnion
      (Monotone.directed_le (f := fun n => ((f n).1 : Set ℕ))
        fun m n hmn => coe_subset.2 (hf.monotone hmn)) hB
    exact hS.good.strongIn_trans (f n).2.1 (strongIn_of_kind_q (f n).2.2 (coe_subset.1 hn))

/-- Two points of the kind `q` that are strong are conjugate. -/
theorem Rich.exists_aut_of_kind_q {b b' : ℕ} (hb : S.kind b = .q) (hb' : S.kind b' = .q)
    (hs : S.StrongIn Set.univ {b}) (hs' : S.StrongIn Set.univ {b'}) :
    ∃ σ ∈ S.autFix ∅, σ b = b' := by
  have hh : IsoOn S S (fun _ => b') (({b} : Finset ℕ) : Set ℕ) := by
    refine ⟨by simp, ?_, ?_, ?_⟩ <;> simp only [coe_singleton, Set.mem_singleton_iff, forall_eq]
    · rw [hb, hb']
    · exact iff_of_false (not_I_self _) (not_I_self _)
    · exact iff_of_false (fun h => R_asymm h h) (fun h => R_asymm h h)
  obtain ⟨σ, hσ, h⟩ := hS.exists_aut hs hh (by simpa using hs')
  exact ⟨σ, hσ, h b (by simp)⟩

/-- Two strong edges are conjugate. -/
theorem Rich.exists_aut_of_edge {a b a' b' : ℕ} (h : S.R a b) (h' : S.R a' b')
    (hs : S.StrongIn Set.univ {a, b}) (hs' : S.StrongIn Set.univ {a', b'}) :
    ∃ σ ∈ S.autFix ∅, σ a = a' ∧ σ b = b' := by
  have hab : b ≠ a := fun e => R_asymm h (e ▸ h)
  have hab' : a' ≠ b' := fun e => R_asymm h' (e ▸ h')
  let g : ℕ → ℕ := fun x => if x = a then a' else b'
  have ga : g a = a' := by simp [g]
  have gb : g b = b' := by simp [g, hab]
  have hh : IsoOn S S g (({a, b} : Finset ℕ) : Set ℕ) := by
    have hI {x y : ℕ} (hy : S.kind y ≠ .line) : ¬ S.I x y := fun h => hy (S.I_right h)
    have hR (x : ℕ) : ¬ S.R x x := fun h => R_asymm h h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [coe_insert, coe_singleton, Set.injOn_pair, ga, gb,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    · exact fun e => absurd e hab'
    · exact ⟨(S.R_left h').trans (S.R_left h).symm, (S.R_right h').trans (S.R_right h).symm⟩
    · simp [hI, S.R_left h, S.R_right h, S.R_left h', S.R_right h']
    · simp [h, h', hR, R_asymm h, R_asymm h']
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_aut hs hh (by simpa [ga, gb] using hs')
  exact ⟨σ, hσ, (hσ' a (by simp)).trans ga, (hσ' b (by simp)).trans gb⟩

/-! ### The formula for adjacent points divides -/

end Rich

/-- The formula `R(x, y)`. -/
def adjFormula : Lang.Formula (Fin 1 ⊕ Fin 1) :=
  Language.Relations.formula₂ (L := Lang) RelSymb.R (Language.Term.var (.inl 0))
    (Language.Term.var (.inr 0))

theorem realize_adjFormula {S : PLS ℕ} {a b : Fin 1 → S.Carrier} :
    adjFormula.Realize (Sum.elim a b) ↔ S.R (a 0) (b 0) :=
  Language.Formula.realize_rel₂

section Rich

variable {S : PLS ℕ} (hS : Rich S)

include hS

/-- A point is adjacent to at most `100` points of a strong set of points of the kind `q`. -/
theorem Rich.not_forall_R {B : Finset ℕ} (hB : S.StrongIn Set.univ B)
    (hq : ∀ u ∈ B, S.kind u = .q) (hcard : #B = 101) (p : ℕ) : ¬ ∀ u ∈ B, S.R p u := by
  intro hR
  obtain ⟨u₀, hu₀⟩ : B.Nonempty := card_pos.1 (by omega)
  have hkp : S.kind p = .p := S.R_left (hR u₀ hu₀)
  have hpB : p ∉ B := fun h => by simpa [hkp] using hq p h
  -- the predimension of `B ∪ {p}` is at most that of `B`
  have hδ : S.δ (insert p B) ≤ S.δ B := by
    have hle : #B ≤ #(pairs S.R (insert p B)) := by
      refine card_le_card_of_injOn (fun u => (p, u)) (fun u hu => ?_) (by simp)
      have hu : u ∈ B := hu
      simp [hu, hR u hu]
    rw [δ_of_kind_q hq, δ_of_points (by simpa [hkp] using fun u hu => by simp [hq u hu]),
      card_insert_of_notMem hpB]
    push_cast
    omega
  -- so there is a closed set larger than `B` whose predimension is not larger
  let V := S.cl Set.univ (insert p B)
  have hBV : insert p B ⊆ V := hS.good.subset_cl (Set.subset_univ _)
  have hV : S.StrongIn Set.univ V := hS.good.strongIn_cl (Set.subset_univ _)
  have hB' : S.ClosedIn V B :=
    hB.1.mono (Set.subset_univ _) (coe_subset.2 ((subset_insert p B).trans hBV))
  obtain ⟨Z, hZ, hZV, hZδ, -⟩ := exists_closed
    ((hS.good.inK V hV.1).1.mono_const (by norm_num : 3 ≤ 9)) hBV (thin_insert hB' p)
  have := hB.2 Z (hZV.trans hV.1) ((ssubset_insert hpB).trans_subset hZ)
  omega

/-- Let `b` be a strong point of the kind `q`. Then the formula `R(x, b)` divides over the empty
set. -/
theorem Rich.divides_adjFormula {b : ℕ} (hb : S.kind b = .q) (hs : S.StrongIn Set.univ {b}) :
    adjFormula.Divides (M := S.Carrier) (fun _ => b) ∅ := by
  obtain ⟨U, hU, hUq, hUs⟩ := hS.exists_infinite_strongIn
  let u : ℕ ↪ ℕ := hU.natEmbedding.trans (Function.Embedding.subtype _)
  have hu : ∀ i, u i ∈ U := fun i => (hU.natEmbedding _ i).2
  let c : ℕ → Fin 1 → S.Carrier := fun i _ => u i
  refine ⟨S.Carrier, inferInstance, Language.ElementaryEmbedding.refl Lang S.Carrier, 101, c,
    fun i => ?_, fun s hs => ?_⟩
  · rw [Set.image_empty, Language.sameTypeOver_empty_iff]
    obtain ⟨σ, hσ, h⟩ := hS.exists_aut_of_kind_q hb (hUq _ (hu i)) hs
      (hUs {u i} (by simpa using hu i))
    have key := ((equivOfMem hσ).sameType fun _ : Fin 1 => (b : S.Carrier)).symm
    have e : equivOfMem hσ ∘ (fun _ : Fin 1 => (b : S.Carrier)) = c i := funext fun _ => h
    rwa [e] at key
  · rintro ⟨a, ha⟩
    refine hS.not_forall_R (B := s.map u) (hUs _ ?_) ?_ (by simpa using hs) (a 0) ?_
    · simpa [Set.subset_def] using fun i _ => hu i
    · simpa using fun i _ => hUq _ (hu i)
    · simpa using fun i hi => realize_adjFormula.1 (ha i hi)

end Rich

/-! ### Half graphs in rich structures -/

section Rich

variable {S : PLS ℕ} (hS : Rich S)

include hS

/-- Every rich structure contains an arbitrarily large half graph on a line: there are points `a i`
of the kind `p` and `b j` of the kind `q`, for `i, j < k`, such that `a i` and `b j` form a strong
edge if `i < j`, and are independent if `j ≤ i`. -/
theorem Rich.exists_halfGraph (k : ℕ) : ∃ a b : ℕ → ℕ,
    (∀ j < k, S.kind (b j) = .q ∧ S.StrongIn Set.univ {b j}) ∧
    (∀ i < k, ∀ j < k, i < j → S.R (a i) (b j) ∧ S.StrongIn Set.univ {a i, b j}) ∧
    ∀ i < k, ∀ j < k, j ≤ i →
      S.rk Set.univ {a i, b j} = S.rk Set.univ {a i} + S.rk Set.univ {b j} := by
  let V : Finset HalfGraph :=
    insert .line ((range k).image HalfGraph.p ∪ (range k).image HalfGraph.q)
  have hl : HalfGraph.line ∈ V := mem_insert_self _ _
  have hp : ∀ i < k, HalfGraph.p i ∈ V := fun i hi => by simp [V, hi]
  have hq : ∀ j < k, HalfGraph.q j ∈ V := fun j hj => by simp [V, hj]
  have hV := halfGraph.inK hl
  obtain ⟨h, hh, -, hs⟩ := hS.extend' hV hV.good.strongIn_empty (f := fun _ => 0)
    ⟨by simp, by simp, by simp, by simp⟩ (by simpa using hS.good.strongIn_empty)
  -- the images of the closed subsets of the half graph are strong
  have key : ∀ X : Finset HalfGraph, halfGraph.ClosedIn V X → S.StrongIn Set.univ (X.image h) := by
    intro X hX
    refine hS.good.strongIn_trans hs ?_
    rw [coe_image]
    exact (hh.strongIn_image subset_rfl hX.subset).2 (halfGraph.strongIn hl hX)
  have hpk : ∀ i < k, S.kind (h (.p i)) = .p := fun i hi => hh.kind _ (hp i hi)
  have hqk : ∀ j < k, S.kind (h (.q j)) = .q := fun j hj => hh.kind _ (hq j hj)
  have hps : ∀ i < k, S.StrongIn Set.univ {h (.p i)} := fun i hi => by
    simpa using key {.p i} (closedIn_singleton (hp i hi))
  have hqs : ∀ j < k, S.StrongIn Set.univ {h (.q j)} := fun j hj => by
    simpa using key {.q j} (closedIn_singleton (hq j hj))
  refine ⟨fun i => h (.p i), fun j => h (.q j), fun j hj => ⟨hqk j hj, hqs j hj⟩,
    fun i hi j hj hij => ⟨?_, ?_⟩, fun i hi j hj hij => ?_⟩
  · exact (hh.adj _ (hp i hi) _ (hq j hj)).2 (halfGraph.R_iff.2 hij)
  · simpa using key _ (halfGraph.closedIn_edge hij (hp i hi) (hq j hj))
  · -- the closure of two independent points contains the line
    have hYV : (({.p i, .q j, .line} : Finset HalfGraph) : Set HalfGraph) ⊆ V := by
      simp [Set.insert_subset_iff, hp i hi, hq j hj, hl]
    have hY := key _ (halfGraph.closedIn_of_line_mem hYV (by simp))
    have hC := hS.good.strongIn_cl (Set.subset_univ (({h (.p i), h (.q j)} : Finset ℕ) : Set ℕ))
    have hsub := hS.good.subset_cl (Set.subset_univ (({h (.p i), h (.q j)} : Finset ℕ) : Set ℕ))
    have hpC := hsub (mem_insert_self _ _)
    have hqC := hsub (mem_insert_of_mem (mem_singleton_self _))
    have hlC := hC.1.line (h .line) (Set.mem_univ _) _ hpC _ hqC
      (fun e => by simpa [hpk i hi, hqk j hj] using congrArg S.kind e)
      (fun ha => by
        have := (hh.adj_iff (hp i hi) (hq j hj)).1 ha
        simp [halfGraph.adj_iff] at this
        omega)
      ((hh.inc _ (hp i hi) _ hl).2 ⟨by simp, rfl⟩) ((hh.inc _ (hq j hj) _ hl).2 ⟨by simp, rfl⟩)
    have h₁ := hY.δ_le hC.1 (by simp [insert_subset_iff, hpC, hqC, hlC])
    rw [hh.δ_image hYV, halfGraph.δ_of_line_mem (by simp)] at h₁
    have h₂ := hS.good.rk_submodular (Set.subset_univ (({h (.p i)} : Finset ℕ) : Set ℕ))
      (Set.subset_univ (({h (.q j)} : Finset ℕ) : Set ℕ))
    have h₃ := hS.good.rk_nonneg
      (Set.subset_univ (({h (.p i)} ∩ {h (.q j)} : Finset ℕ) : Set ℕ))
    have h₄ : S.rk Set.univ {h (.p i)} = 101 := by
      rw [hS.good.rk_eq (hps i hi), δ_singleton, hpk i hi, weight]
    have h₅ : S.rk Set.univ {h (.q j)} = 101 := by
      rw [hS.good.rk_eq (hqs j hj), δ_singleton, hqk j hj, weight]
    have h₆ : #({.p i, .q j, .line} : Finset HalfGraph) = 3 := by simp
    change _ ≤ S.rk Set.univ {h (.p i), h (.q j)} at h₁
    change S.rk Set.univ {h (.p i), h (.q j)} = S.rk Set.univ {h (.p i)} + S.rk Set.univ {h (.q j)}
    rw [← insert_eq] at h₂
    omega

/-- Let `a` and `b` be the points of a strong edge, and let `{b}` be strong, too; this follows from
the other hypotheses. Then every formula `φ(x; y)` for which `φ(x; b, …, b)` is satisfied by `a` and
forks over the empty set has the order property. -/
theorem Rich.hasOrderProperty {a b : ℕ} (hab : S.R a b) (hs : S.StrongIn Set.univ {a, b})
    (hb : S.StrongIn Set.univ {b}) {n : ℕ} {φ : Lang.Formula (Fin 1 ⊕ Fin n)}
    (hφ : φ.Realize (M := S.Carrier) (Sum.elim (fun _ => a) fun _ => b))
    (hf : φ.Forks (M := S.Carrier) (fun _ => b) ∅) :
    (Lang.completeTheory S.Carrier).HasOrderProperty φ := by
  refine Language.Theory.hasOrderProperty_iff_forall_nat.2 fun k => ?_
  have : Nonempty S.Carrier := ⟨a⟩
  obtain ⟨a', b', hb', h₁, h₂⟩ := hS.exists_halfGraph k
  refine ⟨S.Carrier, inferInstance, inferInstance, inferInstance, fun i _ => a' i, fun j _ => b' j,
    fun i j => ⟨fun hij => ?_, fun hij => ?_⟩⟩
  · -- if `j ≤ i`, then the two points are independent, but `φ(x; b' j, …, b' j)` forks
    by_contra hlt
    have hrk := h₂ i i.2 j j.2 (not_lt.1 hlt)
    refine hS.not_forks (a := fun _ => a' i) (b := fun _ => b' j) ?_ hij ?_
    · have h1 : vals (fun _ : Fin 1 => a' i) = {a' i} := by simp [vals]
      rw [h1]
      rcases n with _ | n
      · have h0 : vals (fun _ : Fin 0 => b' j) = ∅ := by simp [vals]
        rw [h0, union_empty, hS.good.rk_empty, add_zero]
      · have h2 : vals (fun _ : Fin (n + 1) => b' j) = {b' j} := by
          ext x
          simp [mem_vals, eq_comm]
        rw [h2, ← insert_eq, hrk]
    · obtain ⟨σ, hσ, h⟩ := hS.exists_aut_of_kind_q (S.R_right hab) (hb' j j.2).1 hb (hb' j j.2).2
      have key := hf.equiv (equivOfMem hσ)
      have e : equivOfMem hσ ∘ (fun _ : Fin n => (b : S.Carrier)) = fun _ => b' j :=
        funext fun _ => h
      rwa [Set.image_empty, e] at key
  · -- if `i < j`, then the two points form a strong edge, like `a` and `b`
    obtain ⟨hR, hs'⟩ := h₁ i i.2 j j.2 hij
    obtain ⟨σ, hσ, ha, hb⟩ := hS.exists_aut_of_edge hab hR hs hs'
    have key := (realize_sum_perm_iff hσ φ (fun _ => a) fun _ => b).2 hφ
    rw [ha, hb] at key
    exact key

end Rich

end P0110
