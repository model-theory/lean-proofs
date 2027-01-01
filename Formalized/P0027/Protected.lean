module

public import Formalized.P0027.Hull

/-!
# P0027: thin elements and protected submodels

This file contains the two notions of Section 3 of the paper that control the extensions of a
submodel `H`, and the lemmas of Section 4 about them. We write `H ≤ D` for submodels of one large
model `V`.

* `P0027.IsBelow H v`: the element `v` is smaller than all nonstandard elements of `H`. The paper
  writes `v ∈ J_H(D)` for this, if `v ∈ D`.
* `P0027.IsThin H x` (Definition 3.1): the element `x` is thin over `H`.
* `P0027.IsProtected H D` (Definition 3.2): the submodel `H` is protected in `D`.
* `P0027.IsShort K`: a property that the union of a chain as in Lemma 4.1 has. The proof of this
  lemma needs only this property.
* `P0027.Shows r H c a e` (Definition 3.4): the table `e` shows the set `r` over `H(c)`.
* `P0027.Reflects r M`: the property of the model `M` in Proposition 3.6 from which the results on
  its extensions follow.

The paper speaks of coded sets with at most `ℓ` elements. Here such a set is given by a sequence `Y`
and the number `ℓ`. Its elements are the entries `znth Y l` with `l < ℓ`. So we never need the
number of elements of a coded set.

In the paper, a thin element `x` lies in some extension of `H`. If `H` is countable and `V` is
countably saturated, then the type of such an element is realized in `V`. So it is enough to look at
elements of `V`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {H K D L : Submodel V}

/-! ### Small elements -/

/-- The element `v` is smaller than all nonstandard elements of the submodel `H`. -/
def IsBelow (H : Submodel V) (v : V) : Prop := ∀ t ∈ H, IsNonstandardElement t → v < t

theorem IsBelow.mono (h : H ≤ K) {v : V} (hv : IsBelow K v) : IsBelow H v := fun t ht ↦ hv t (h ht)

theorem IsBelow.of_le {v w : V} (hw : IsBelow H w) (h : v ≤ w) : IsBelow H v :=
  fun t ht htn ↦ h.trans_lt (hw t ht htn)

theorem IsBelow.natCast (n : ℕ) : IsBelow H (n : V) := fun _ _ ht ↦ ht n

/-- The least element without a property that is definable over `H` belongs to `H`. -/
theorem exists_least_not {P : V → Prop} (hP : PredOver H fun v : Fin 1 → V ↦ P (v 0)) {v : V}
    (hv : ¬P v) : ∃ z ∈ H, z ≤ v ∧ ¬P z ∧ ∀ y < z, P y := by
  have hP' : PredOver ⊤ fun v : Fin 1 → V ↦ P (v 0) := hP.mono le_top
  obtain ⟨y, hy, hy'⟩ := PredOver.exists_min (P := fun z ↦ ¬P z) (by show_over) ⟨v, hv⟩
  obtain ⟨z, hzH, hz, hz'⟩ := PredOver.exists_mem (P := fun z ↦ ¬P z ∧ ∀ y < z, P y)
    (by show_over) ⟨y, hy, fun x hx ↦ not_not.mp (hy' x hx)⟩
  exact ⟨z, hzH, not_lt.mp fun h ↦ hv (hz' v h), hz, hz'⟩

theorem isNonstandardElement_of_not {P : V → Prop} (h : ∀ n : ℕ, P n) {z : V} (hz : ¬P z) :
    IsNonstandardElement z := fun n ↦ by
  by_contra! hcon
  obtain ⟨m, rfl⟩ := eq_nat_of_le_nat hcon
  exact hz (h m)

/-- A property that is definable over `H` and that all standard numbers have is true for all
elements below `H`. -/
theorem IsBelow.forall {P : V → Prop} (hP : PredOver H fun v : Fin 1 → V ↦ P (v 0))
    (h : ∀ n : ℕ, P n) {v : V} (hv : IsBelow H v) : P v := by
  by_contra hcon
  obtain ⟨z, hzH, hzv, hz, -⟩ := exists_least_not hP hcon
  exact (hv z hzH (isNonstandardElement_of_not h hz)).not_ge hzv

/-- Overspill in a nonstandard submodel `H`: a property that is definable over `H` and that all
standard numbers have is true for all numbers up to some nonstandard element of `H`. -/
theorem exists_nonstandard_mem {P : V → Prop} (hP : PredOver H fun v : Fin 1 → V ↦ P (v 0))
    (h : ∀ n : ℕ, P n) (hH : ∃ t ∈ H, IsNonstandardElement t) :
    ∃ d ∈ H, IsNonstandardElement d ∧ ∀ y ≤ d, P y := by
  by_cases hall : ∀ y, P y
  · obtain ⟨t, ht, htn⟩ := hH
    exact ⟨t, ht, htn, fun y _ ↦ hall y⟩
  · push Not at hall
    obtain ⟨v, hv⟩ := hall
    obtain ⟨z, hzH, -, hz, hz'⟩ := exists_least_not hP hv
    have hzn := isNonstandardElement_of_not h hz
    obtain ⟨d, rfl⟩ := exists_add_of_le (pos_iff_one_le.mp ((by simpa using hzn 0 : 0 < z)))
    refine ⟨d, ?_, fun n ↦ ?_, fun y hy ↦ hz' y (by rw [add_comm]; exact lt_succ_iff_le.mpr hy)⟩
    · simpa using FunOver.mem (K := H) (f := fun x ↦ x - 1) (by show_over) hzH
    · have := hzn (n + 1)
      rw [add_comm 1 d] at this
      push_cast at this
      simpa using this

/-- Let `f` be a function that is definable over `H` and that maps standard numbers to standard
numbers. Then it maps elements below `H` to elements below `H`. For example, the elements below `H`
are closed under exponentiation. -/
theorem IsBelow.app_over {f : V → V} (hf : FunOver H fun v : Fin 1 → V ↦ f (v 0))
    (hs : ∀ n : ℕ, ∃ m : ℕ, f n = m) {v : V} (hv : IsBelow H v) : IsBelow H (f v) := by
  intro t ht htn
  refine hv.forall (P := fun v ↦ f v < t) (by show_over) fun n ↦ ?_
  obtain ⟨m, hm⟩ := hs n
  rw [hm]
  exact htn m

theorem IsBelow.app {f : V → V} (hf : DefFun fun v : Fin 1 → V ↦ f (v 0))
    (hs : ∀ n : ℕ, ∃ m : ℕ, f n = m) {v : V} (hv : IsBelow H v) : IsBelow H (f v) :=
  hv.app_over (.of_defFun hf) hs

theorem IsBelow.pair {v w : V} (hv : IsBelow H v) (hw : IsBelow H w) : IsBelow H ⟪v, w⟫ := by
  have h₁ : IsBelow H (max v w) := by rcases max_cases v w with h | h <;> rw [h.1] <;> assumption
  refine (IsBelow.app (f := fun u ↦ ⟪u, u⟫) (by show_definable) (fun n ↦ ⟨Nat.pair n n, ?_⟩)
    h₁).of_le (pair_le_pair (le_max_left v w) (le_max_right v w))
  rw [coe_pair_eq_pair_coe]

theorem natCast_unpair (n : ℕ) : π₁ (n : V) = ((Nat.unpair n).1 : V) ∧
    π₂ (n : V) = ((Nat.unpair n).2 : V) := by
  have : (n : V) = ⟪((Nat.unpair n).1 : V), ((Nat.unpair n).2 : V)⟫ := by
    rw [← coe_pair_eq_pair_coe, Nat.pair_unpair]
  rw [this]
  simp

theorem IsBelow.app₂ {f : V → V → V} (hf : DefFun fun v : Fin 2 → V ↦ f (v 0) (v 1))
    (hs : ∀ m n : ℕ, ∃ k : ℕ, f m n = k) {v w : V} (hv : IsBelow H v) (hw : IsBelow H w) :
    IsBelow H (f v w) := by
  have := IsBelow.app (f := fun u ↦ f (π₁ u) (π₂ u)) (by show_definable [hf.app₂]) (fun n ↦ by
    rw [(natCast_unpair n).1, (natCast_unpair n).2]; exact hs _ _) (hv.pair hw)
  simpa using this

theorem IsBelow.add {v w : V} (hv : IsBelow H v) (hw : IsBelow H w) : IsBelow H (v + w) :=
  .app₂ (f := fun x y ↦ x + y) (by show_definable) (fun m n ↦ ⟨m + n, by push_cast; rfl⟩) hv hw

theorem IsBelow.mul {v w : V} (hv : IsBelow H v) (hw : IsBelow H w) : IsBelow H (v * w) :=
  .app₂ (f := fun x y ↦ x * y) (by show_definable) (fun m n ↦ ⟨m * n, by push_cast; rfl⟩) hv hw

theorem IsBelow.zero : IsBelow H (0 : V) := by simpa using IsBelow.natCast (H := H) 0

theorem IsBelow.one : IsBelow H (1 : V) := by simpa using IsBelow.natCast (H := H) 1

theorem IsBelow.two : IsBelow H (2 : V) := by simpa using IsBelow.natCast (H := H) 2

theorem znth_le (s i : V) : znth s i ≤ s := by
  by_cases h : Seq s ∧ i < lh s
  · exact ((le_pair_right i (znth s i)).trans_lt (lt_of_mem (h.1.znth h.2))).le
  · rw [znth_prop_not (by rwa [not_and_or, not_lt] at h)]
    exact zero_le

/-- If `x` lies below an element of `K`, then `K` is cofinal in `K(x)`. -/
theorem Submodel.exists_lt_of_mem_hull {x b : V} (hb : b ∈ K) (hx : x < b) {y : V}
    (hy : y ∈ K.hull x) : ∃ z ∈ K, y < z := by
  obtain ⟨f, hf, rfl⟩ := hy
  obtain ⟨s, hs, hs'⟩ := hf.exists_code hb
  refine ⟨s + 1, FunOver.mem (f := fun x ↦ x + 1) (by show_over) hs, ?_⟩
  rw [← hs' x hx]
  exact lt_succ_iff_le.mpr (znth_le _ _)

theorem exists_natCast_or (x : V) : (∃ k : ℕ, x = k) ∨ IsNonstandardElement x := by
  by_cases h : IsNonstandardElement x
  · exact .inr h
  · unfold IsNonstandardElement at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    exact .inl (eq_nat_of_le_nat hn)

/-! ### Thin elements and protected submodels -/

/-- The element `x` is *thin over `H`* (Definition 3.1): it does not belong to `H`, it belongs to
very small coded sets of `H`, and `H(x)` has no element that is larger than all standard numbers and
smaller than all nonstandard elements of `H`. -/
structure IsThin (H : Submodel V) (x : V) : Prop where
  notMem : x ∉ H
  /-- Property (T1). -/
  exists_code : ∀ d ∈ H, IsNonstandardElement d → ∃ B ∈ H, ∃ l < d, znth B l = x
  /-- Property (T2). -/
  exists_le : ∀ f : V → V, (FunOver H fun v : Fin 1 → V ↦ f (v 0)) → IsNonstandardElement (f x) →
    ∃ d ∈ H, IsNonstandardElement d ∧ d ≤ f x

/-- The submodel `H` is *protected in `D`* (Definition 3.2). The conditions are about all sequences
`Y ∈ D` and all numbers `ℓ ∈ D` below `H`. -/
structure IsProtected (H D : Submodel V) : Prop where
  /-- Property (P1): the first `ℓ` entries of `Y` leave a gap above the elements below `H`. -/
  gap : ∀ Y ∈ D, ∀ ℓ ∈ D, IsBelow H ℓ → ∃ v ∈ D, IsBelow H v ∧ ∃ t ∈ H, IsNonstandardElement t ∧
    ∀ l < ℓ, ¬(v < znth Y l ∧ znth Y l < t)
  /-- Property (P2): every thin element belongs to a coded set of `H` that contains none of the
  first `ℓ` entries of `Y`. -/
  avoid : ∀ Y ∈ D, ∀ ℓ ∈ D, IsBelow H ℓ → ∀ x, IsThin H x → ∃ B ∈ H, x ∈ B ∧
    ∀ l < ℓ, znth Y l ∉ B

/-- The submodel `K` is *short*: for every `p ∈ K` there is a nonstandard element of `K` that is
smaller than all nonstandard elements that are definable from `p`. The unions of the chains in
Lemma 4.1 have this property. (In the literature the word *short* has another meaning for models of
Peano arithmetic.) -/
def IsShort (K : Submodel V) : Prop := ∀ p ∈ K, ∃ t ∈ K, IsNonstandardElement t ∧
  ∀ f : V → V, (DefFun fun v : Fin 1 → V ↦ f (v 0)) → IsNonstandardElement (f p) → t < f p

/-- Lemma 4.1: if `c` fills the standard cut of a short submodel `H`, then `H` is protected
in `H(c)`. -/
theorem IsShort.isProtected (hH : IsShort H) {c : V} (hcH : IsBelow H c) :
    IsProtected H (H.hull c) := by
  -- a sequence and its length are definable from `c` and from one parameter `p ∈ H`
  have key : ∀ Y ∈ H.hull c, ∀ ℓ ∈ H.hull c, ∃ F L : V → V,
      (FunOver H fun v : Fin 1 → V ↦ F (v 0)) ∧ (FunOver H fun v : Fin 1 → V ↦ L (v 0)) ∧
      Y = F c ∧ ℓ = L c ∧ ∃ t ∈ H, IsNonstandardElement t ∧
        (∀ n : ℕ, L n < t → ∃ k : ℕ, L n = k) ∧
        ∀ n l : ℕ, znth (F n) l < t → ∃ k : ℕ, znth (F n) l = k := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨L, hL, rfl⟩
    obtain ⟨p₁, hp₁, g₁, hg₁, hF'⟩ := id hF
    obtain ⟨p₂, hp₂, g₂, hg₂, hL'⟩ := id hL
    obtain ⟨t, ht, htn, h⟩ := hH ⟪p₁, p₂⟫ (H.pair_mem hp₁ hp₂)
    have hF'' (x : V) : F x = g₁ (p₁ :> ![x]) := hF' ![x]
    have hL'' (x : V) : L x = g₂ (p₂ :> ![x]) := hL' ![x]
    have hst {x : V} (hx : x < t) (h : IsNonstandardElement x → t < x) : ∃ k : ℕ, x = k :=
      (exists_natCast_or x).resolve_right fun hn ↦ (h hn).not_gt hx
    refine ⟨F, L, hF, hL, rfl, rfl, t, ht, htn, fun n hn ↦ hst hn ?_, fun n l hn ↦ hst hn ?_⟩
    · have := h (fun u ↦ g₂ (π₂ u :> ![(n : V)])) (hg₂.comp (F := fun v : Fin 1 → V ↦
        π₂ (v 0) :> ![(n : V)]) (.vecCons (.pi₂ (.proj 0)) (.vecCons (.natCast n) .vecEmpty)))
      rwa [pi₂_pair, ← hL''] at this
    · have := h (fun u ↦ znth (g₁ (π₁ u :> ![(n : V)])) (l : V)) (.znth (hg₁.comp
        (F := fun v : Fin 1 → V ↦ π₁ (v 0) :> ![(n : V)])
          (.vecCons (.pi₁ (.proj 0)) (.vecCons (.natCast n) .vecEmpty))) (.natCast l))
      rwa [pi₁_pair, ← hF''] at this
  refine ⟨fun Y hY ℓ hℓ hℓb ↦ ?_, fun Y hY ℓ hℓ hℓb x hx ↦ ?_⟩
  · obtain ⟨F, L, hF, hL, rfl, rfl, t, ht, htn, hLs, hFs⟩ := key Y hY ℓ hℓ
    obtain ⟨g, hg, hg'⟩ := PredOver.exists_least (K := H) (k := 1) (P := fun v w ↦ L (w 0) < t →
      ∀ l < L (w 0), ¬(v < znth (F (w 0)) l ∧ znth (F (w 0)) l < t)) (by show_over)
    have hg'' (x : V) := hg' ![x] ⟨t, fun _ l _ h ↦ absurd (h.1.trans h.2) (_root_.lt_irrefl _)⟩
    have hg₁ : FunOver H fun v : Fin 1 → V ↦ g ![v 0] :=
      hg.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)
    refine ⟨g ![c], ⟨fun x ↦ g ![x], hg₁, rfl⟩, hcH.app_over (f := fun x ↦ g ![x]) hg₁ fun n ↦ ?_,
      t, ht, htn, (hg'' c).1 (hℓb t ht htn)⟩
    -- the least number for a standard `n` is standard
    refine (exists_natCast_or _).resolve_right fun hn ↦ ?_
    obtain ⟨e, he⟩ := exists_add_of_le (pos_iff_one_le.mp (by simpa using hn 0 : 0 < g ![(n : V)]))
    have hen : IsNonstandardElement e := fun k ↦ by
      have := hn (k + 1)
      rw [he, add_comm 1 e] at this
      push_cast at this
      simpa using this
    refine (hg'' n).2 e (by rw [he]; simp) fun h₁ l hl ⟨h₂, h₃⟩ ↦ ?_
    change L n < t at h₁
    change l < L n at hl
    change znth (F n) l < t at h₃
    obtain ⟨k, hk⟩ := hLs n h₁
    rw [hk] at hl
    obtain ⟨l, rfl⟩ := eq_nat_of_lt_nat hl
    obtain ⟨i, hi⟩ := hFs n l h₃
    change e < znth (F n) l at h₂
    rw [hi] at h₂
    exact (hen i).not_gt h₂
  · obtain ⟨F, L, hF, hL, rfl, rfl, t, ht, htn, hLs, hFs⟩ := key Y hY ℓ hℓ
    -- the least number `i` such that `y` belongs to the set with the number `i`
    obtain ⟨g, hg, hg'⟩ := PredOver.exists_least (K := H) (k := 1)
      (P := fun i w ↦ i = t ∨ (L i < t ∧ ∃ l < L i, znth (F i) l = w 0)) (by show_over)
    have hg₁ : FunOver H fun v : Fin 1 → V ↦ g ![v 0] :=
      hg.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)
    obtain ⟨h₁, h₂⟩ := hg' ![x] ⟨t, .inl rfl⟩
    have hn : IsNonstandardElement (g ![x]) := by
      refine (exists_natCast_or _).resolve_left fun ⟨n, hn⟩ ↦ ?_
      rw [hn] at h₁
      rcases h₁ with h | ⟨h, l, hl, hlx⟩
      · exact (htn n).ne h
      · obtain ⟨k, hk⟩ := hLs n h
        rw [hk] at hl
        obtain ⟨l, rfl⟩ := eq_nat_of_lt_nat hl
        have hl' := H.natCast_mem l
        change znth (F n) l = x at hlx
        exact hx.notMem (hlx ▸ FunOver.mem (f := fun x ↦ znth (F x) l) (by show_over)
          (H.natCast_mem n))
    obtain ⟨d, hd, hdn, hdle⟩ := hx.exists_le (fun x ↦ g ![x]) hg₁ hn
    obtain ⟨B₀, hB₀, l₀, hl₀, h₃⟩ := hx.exists_code t ht htn
    obtain ⟨B, hB, hB'⟩ := PredOver.exists_code (K := H) (b := B₀ + 1) (P := fun y ↦
      (∃ l < t, znth B₀ l = y) ∧ ∀ i < d, ¬(L i < t ∧ ∃ l < L i, znth (F i) l = y))
        (by show_over) (FunOver.mem (f := fun x ↦ x + 1) (by show_over) hB₀)
    refine ⟨B, hB, (hB' x).mpr ⟨lt_succ_iff_le.mpr (h₃ ▸ znth_le _ _), ⟨l₀, hl₀, h₃⟩,
      fun i hi h ↦ h₂ i (hi.trans_le hdle) (.inr h)⟩, fun l hl hlB ↦ ?_⟩
    exact ((hB' _).mp hlB).2.2 c (hcH d hd hdn) ⟨hℓb t ht htn, l, hl, rfl⟩

/-- The hypothesis of Lemma 4.2. -/
def IsTame (H K D : Submodel V) : Prop :=
  ∀ Y ∈ D, ∀ ℓ ∈ K, IsBelow H ℓ → ∃ W ∈ K, ∃ w ∈ K, IsBelow H w ∧ ∃ d ∈ H, IsNonstandardElement d ∧
    ∀ B ∈ H, ∀ l < ℓ, (∃ i < d, znth B i = znth Y l) → ∃ j < w, znth W j = znth Y l

/-- The first part of Lemma 4.2. -/
theorem IsTame.exists_ge (h : IsTame H K D) (hp : IsProtected H K)
    {u : V} (hu : u ∈ D) (huH : IsBelow H u) : ∃ v ∈ K, IsBelow H v ∧ u ≤ v := by
  obtain ⟨Y, hY, hY'⟩ := FunOver.exists_code (K := D) (f := fun _ ↦ u) (.const hu) D.one_mem
  obtain ⟨W, hW, w, hw, hwb, d, hd, hdn, h₁⟩ := h Y hY 1 K.one_mem .one
  obtain ⟨B, hB, hB'⟩ := FunOver.exists_code (K := H) (f := fun i ↦ i) (.proj 0) hd
  have hud := huH d hd hdn
  obtain ⟨j, hj, h₂⟩ := h₁ B hB 0 (by simp) ⟨u, hud, by rw [hB' u hud, hY' 0 (by simp)]⟩
  rw [hY' 0 (by simp)] at h₂
  obtain ⟨v, hv, hvb, t, ht, htn, h₃⟩ := hp.gap W hW w hw hwb
  have h₄ := h₃ j hj
  rw [h₂] at h₄
  exact ⟨v, hv, hvb, not_lt.mp fun h ↦ h₄ ⟨h, huH t ht htn⟩⟩

/-- Lemma 4.2: a criterion for extensions in which a protected submodel remains protected. -/
theorem IsTame.isProtected (h : IsTame H K D) (hKD : K ≤ D)
    (hp : IsProtected H K) : IsProtected H D where
  gap Y hY ℓ hℓ hℓb := by
    obtain ⟨ℓ', hℓ', hℓ'b, hle⟩ := h.exists_ge hp hℓ hℓb
    obtain ⟨W, hW, w, hw, hwb, d, hd, hdn, h₁⟩ := h Y hY ℓ' hℓ' hℓ'b
    obtain ⟨B, hB, hB'⟩ := FunOver.exists_code (K := H) (f := fun i ↦ i) (.proj 0) hd
    obtain ⟨v, hv, hvb, t, ht, htn, h₂⟩ := hp.gap W hW w hw hwb
    have hmin : min t d ∈ H ∧ IsNonstandardElement (min t d) := by
      rcases min_cases t d with h | h <;> rw [h.1]
      exacts [⟨ht, htn⟩, ⟨hd, hdn⟩]
    refine ⟨v, hKD hv, hvb, _, hmin.1, hmin.2, fun l hl ⟨h₃, h₄⟩ ↦ ?_⟩
    obtain ⟨h₄, h₅⟩ := lt_min_iff.mp h₄
    obtain ⟨j, hj, h₆⟩ := h₁ B hB l (hl.trans_le hle) ⟨_, h₅, hB' _ h₅⟩
    exact h₂ j hj (by rw [h₆]; exact ⟨h₃, h₄⟩)
  avoid Y hY ℓ hℓ hℓb x hx := by
    obtain ⟨ℓ', hℓ', hℓ'b, hle⟩ := h.exists_ge hp hℓ hℓb
    obtain ⟨W, hW, w, hw, hwb, d, hd, hdn, h₁⟩ := h Y hY ℓ' hℓ' hℓ'b
    obtain ⟨B₀, hB₀, l₀, hl₀, h₂⟩ := hx.exists_code d hd hdn
    obtain ⟨B₁, hB₁, hxB₁, h₃⟩ := hp.avoid W hW w hw hwb x hx
    obtain ⟨B, hB, hB'⟩ := PredOver.exists_code (K := H) (b := B₁)
      (P := fun y ↦ y ∈ B₁ ∧ ∃ i < d, znth B₀ i = y) (by show_over) hB₁
    refine ⟨B, hB, (hB' x).mpr ⟨lt_of_mem hxB₁, hxB₁, l₀, hl₀, h₂⟩, fun l hl hlB ↦ ?_⟩
    obtain ⟨-, h₄, h₅⟩ := (hB' _).mp hlB
    obtain ⟨j, hj, h₆⟩ := h₁ B₀ hB₀ l (hl.trans_le hle) h₅
    exact h₃ j hj (h₆ ▸ h₄)

/-- Lemma 4.3: a protected submodel `H` remains protected if we add an element that is smaller than
some element below `H`. -/
theorem IsProtected.hull_of_lt (hp : IsProtected H K) {w m : V} (hm : m ∈ K)
    (hmH : IsBelow H m) (hw : w < m) : IsProtected H (K.hull w) := by
  have key : ∀ Y ∈ K.hull w, ∀ ℓ ∈ K.hull w, IsBelow H ℓ → ∃ W ∈ K, ∃ k ∈ K, IsBelow H k ∧
      ∀ l < ℓ, ∃ j < k, znth W j = znth Y l := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨L, hL, rfl⟩ hb
    obtain ⟨s, hs, hs'⟩ := hL.exists_code hm
    obtain ⟨v, hv, hvb, t, ht, htn, hgap⟩ := hp.gap s hs m hm hmH
    have hLv : L w ≤ v := not_lt.mp fun h ↦ hgap w hw (by
      rw [hs' w hw]; exact ⟨h, hb t ht htn⟩)
    obtain ⟨W, hW, hW'⟩ := FunOver.exists_code (K := K) (n := ⟪m, v⟫)
      (f := fun j ↦ znth (F (π₁ j)) (π₂ j)) (by show_over) (K.pair_mem hm hv)
    refine ⟨W, hW, _, K.pair_mem hm hv, hmH.pair hvb, fun l hl ↦ ?_⟩
    have h₁ : ⟪w, l⟫ < ⟪m, v⟫ := pair_lt_pair hw (hl.trans_le hLv)
    exact ⟨_, h₁, by rw [hW' _ h₁, pi₁_pair, pi₂_pair]⟩
  refine ⟨fun Y hY ℓ hℓ hℓb ↦ ?_, fun Y hY ℓ hℓ hℓb x hx ↦ ?_⟩
  · obtain ⟨W, hW, k, hk, hkb, h⟩ := key Y hY ℓ hℓ hℓb
    obtain ⟨v, hv, hvb, t, ht, htn, h₁⟩ := hp.gap W hW k hk hkb
    refine ⟨v, K.le_hull w hv, hvb, t, ht, htn, fun l hl ↦ ?_⟩
    obtain ⟨j, hj, h₂⟩ := h l hl
    exact h₂ ▸ h₁ j hj
  · obtain ⟨W, hW, k, hk, hkb, h⟩ := key Y hY ℓ hℓ hℓb
    obtain ⟨B, hB, hxB, h₁⟩ := hp.avoid W hW k hk hkb x hx
    refine ⟨B, hB, hxB, fun l hl ↦ ?_⟩
    obtain ⟨j, hj, h₂⟩ := h l hl
    exact h₂ ▸ h₁ j hj

/-- Lemma 4.4: unions of chains. -/
theorem IsProtected.of_forall (h : ∀ Y ∈ D, ∀ ℓ ∈ D, ∃ L ≤ D, Y ∈ L ∧ ℓ ∈ L ∧ IsProtected H L) :
    IsProtected H D where
  gap Y hY ℓ hℓ hℓH := by
    obtain ⟨L, hL, hYL, hℓL, hp⟩ := h Y hY ℓ hℓ
    obtain ⟨v, hv, h⟩ := hp.gap Y hYL ℓ hℓL hℓH
    exact ⟨v, hL hv, h⟩
  avoid Y hY ℓ hℓ hℓH x hx := by
    obtain ⟨L, -, hYL, hℓL, hp⟩ := h Y hY ℓ hℓ
    exact hp.avoid Y hYL ℓ hℓL hℓH x hx

/-! ### Tables -/

/-- The number `e` codes a table with the entries `e(x, n) ∈ {0, 1}`, where `e(x, n) = 1` if
`⟪x, n⟫ ∈ e`. This table *shows `r` over `H(c)`* at the positions `x < a` (Definition 3.4): for
every natural number `n` there is a colouring `G ∈ H(c)` of the positions with few colours, such
that `e(x, n) = r(n)` if the colour of `x` belongs to `H(c)`. A few positions have the colour `0`,
which means that they have no colour. They are the entries of a short sequence `η`. -/
def Shows (r : Set ℕ) (H : Submodel V) (c a e : V) : Prop :=
  ∀ n : ℕ, ∃ G ∈ H.hull c, ∃ η ∈ H.hull c, ∃ C ∈ H.hull c, IsBelow H C ∧ (∀ x < a, znth G x ≤ C) ∧
    (∀ x < a, znth G x = 0 → ∃ t < C, znth η t = x) ∧
    ∀ x < a, znth G x ∈ H.hull c → znth G x ≠ 0 → (⟪x, (n : V)⟫ ∈ e ↔ n ∈ r)

/-- The property of the model `M` that the construction gives, and that we need for the study of its
extensions. For countably many functions on `M` and for `a ∈ M` there is a countable submodel `H`
that is closed under these functions and contains `a`, such that `H` is protected in `M`, some
nonstandard element `c` of `M` is below `H`, and `M` contains a table that shows `r` over `H(c)` at
all positions below `a`. -/
def Reflects (r : Set ℕ) (M : Submodel V) : Prop :=
  ∀ h : ℕ → V → V, (∀ i, ∀ x ∈ M, h i x ∈ M) → ∀ a ∈ M, ∃ H ≤ M, (H : Set V).Countable ∧ a ∈ H ∧
    (∀ i, ∀ x ∈ H, h i x ∈ H) ∧ IsProtected H M ∧
      ∃ c ∈ M, IsNonstandardElement c ∧ IsBelow H c ∧ ∃ e ∈ M, Shows r H c a e

end P0027
