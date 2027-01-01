module

public import Formalized.P0027.Protected
public import Mathlib.Order.Atoms.Finite

/-!
# P0027: the models between a model and its extension

Let `j : M → N` be an elementary extension of models of Peano arithmetic. The models between `M` and
`N` are the elementary submodels of `N` that contain `M`. They are the elements of the set
`Set.Ici hj.range`, which is ordered by inclusion. The paper writes `Lt(N/M)` for it.

* `P0027.isMinimalExtension_iff`: the extension is minimal if and only if there are exactly two
  models between `M` and `N`, namely `M` and `N`, and they are different.
* `P0027.Submodel.below`: Gaifman's splitting theorem. The elements of `N` that lie below some
  element of `M` form a model.
* `P0027.not_isAtom`, `P0027.infinite_of_isCofinalMap` and `P0027.mem_range_of_finite` (Corollary
  1.4 (a) and (b) of the paper): what this set looks like if `M` has no minimal cofinal extension.
* `P0027.isEmpty_orderIso_mThree` (Corollary 1.4 (c)): this set is not isomorphic to the lattice
  with three atoms between a least and a greatest element. The proof uses
  `P0027.exists_mem_inter`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

universe u v

variable {M : Type u} [ORingStructure M] {N : Type v} [ORingStructure N] {j : M → N}

variable [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- An elementary extension is minimal if and only if `M ≠ N` and there is no model strictly between
`M` and `N`. -/
theorem isMinimalExtension_iff (hj : IsElementary j) :
    IsMinimalExtension j ↔ hj.range ⋖ ⊤ := by
  have htop {A : Type v} [ORingStructure A] {i : A → N} (hi : IsElementary i) :
      hi.range = ⊤ ↔ Function.Surjective i :=
    ⟨fun h y ↦ (h ▸ Submodel.mem_top y : y ∈ hi.range),
      fun h ↦ SetLike.ext fun y ↦ ⟨fun _ ↦ Submodel.mem_top y, fun _ ↦ h y⟩⟩
  constructor
  · intro h
    refine ⟨lt_top_iff_ne_top.mpr fun h' ↦ h.not_surjective fun y ↦
      (h' ▸ Submodel.mem_top y : y ∈ hj.range), fun L hL hL' ↦ ?_⟩
    rcases h.eq_or_eq L Subtype.val L.isElementary_val fun y hy ↦ ⟨⟨y, hL.le hy⟩, rfl⟩ with h₁ | h₁
    · refine hL.ne (SetLike.ext fun y ↦ ⟨fun hy ↦ hL.le hy, fun hy ↦ ?_⟩)
      exact (h₁ ▸ ⟨⟨y, hy⟩, rfl⟩ : y ∈ Set.range j)
    · refine hL'.ne (SetLike.ext fun y ↦ ⟨fun _ ↦ Submodel.mem_top y, fun _ ↦ ?_⟩)
      obtain ⟨x, rfl⟩ := h₁ y
      exact x.2
  · intro h
    refine ⟨hj, fun h' ↦ h.lt.ne (SetLike.ext fun y ↦ ⟨fun _ ↦ Submodel.mem_top y, fun _ ↦ h' y⟩),
      fun A _ i hi hji ↦ ?_⟩
    rcases h.eq_or_eq (c := hi.range) (fun y hy ↦ hji hy) le_top with h₁ | h₁
    · exact .inl (Set.ext fun y ↦ SetLike.ext_iff.mp h₁ y)
    · exact .inr ((htop hi).mp h₁)

/-- The embedding of `M` in a model `L` between `M` and `N`. -/
def intoSubmodel (hj : IsElementary j) (L : Set.Ici hj.range) (x : M) : L.1 := ⟨j x, L.2 ⟨x, rfl⟩⟩

/-- An atom in the set of all models between `M` and `N` is a minimal extension of `M`. -/
theorem isMinimalExtension_of_isAtom (hj : IsElementary j) {L : Set.Ici hj.range}
    (hL : IsAtom L) : IsMinimalExtension (intoSubmodel hj L) where
  isElementary n φ v := (hj n φ v).trans (L.1.isElementary_val n φ (intoSubmodel hj L ∘ v)).symm
  not_surjective h := hL.1 <| le_bot_iff.mp fun y hy ↦ by
    obtain ⟨x, hx⟩ := h ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  eq_or_eq A _ i hi h := by
    have hi' : IsElementary fun x ↦ (i x : N) := fun n φ v ↦
      (hi n φ v).trans (L.1.isElementary_val n φ (i ∘ v))
    have h₁ : hj.range ≤ hi'.range := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    have h₂ : (⟨hi'.range, h₁⟩ : Set.Ici hj.range) ≤ L := by
      rintro _ ⟨x, rfl⟩
      exact (i x).2
    rcases hL.le_iff.mp h₂ with h₃ | h₃
    · refine .inl (Set.Subset.antisymm ?_ h)
      rintro _ ⟨x, rfl⟩
      have h₄ : hi'.range = hj.range := congrArg Subtype.val h₃
      have h₅ : (i x : N) ∈ hi'.range := ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp h₄ (i x : N)).mp h₅
      exact ⟨y, Subtype.ext hy⟩
    · refine .inr fun y ↦ ?_
      have h₄ : hi'.range = L.1 := congrArg Subtype.val h₃
      obtain ⟨x, hx⟩ := (SetLike.ext_iff.mp h₄ (y : N)).mpr y.2
      exact ⟨x, Subtype.ext hx⟩

/-! ### Gaifman's splitting theorem -/

theorem Submodel.exists_matrixToVec_lt (T : Submodel N) {n : ℕ} (v : Fin n → N)
    (hv : ∀ i, ∃ x ∈ T, v i < x) : ∃ x ∈ T, matrixToVec v < x := by
  induction n with
  | zero => exact ⟨1, T.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, h₁⟩ := hv 0
    obtain ⟨y, hy, h₂⟩ := ih (fun i ↦ v i.succ) fun i ↦ hv i.succ
    refine ⟨⟪x, y⟫ + 1, T.closed₂ (f := fun x y ↦ ⟪x, y⟫ + 1) (by show_definable) hx hy, ?_⟩
    rw [matrixToVec_succ, adjoin_def]
    exact add_lt_add_left (pair_lt_pair h₁ h₂) 1

/-- **Gaifman's splitting theorem.** The elements that lie below some element of the submodel `T`
form a submodel. It is a cofinal extension of `T`, and `N` is an end extension of it. -/
def Submodel.below (T : Submodel N) : Submodel N where
  carrier := {y | ∃ x ∈ T, y < x}
  closed' := fun {n} f hf v hv ↦ by
    obtain ⟨b, hb, h⟩ := T.exists_matrixToVec_lt v hv
    -- the value is definable from the code of the tuple
    have h₁ : f v ∈ T.hull (matrixToVec v) :=
      ⟨fun u ↦ f fun i ↦ nth u ((i : ℕ) : N), .of_defFun (hf.comp
        (F := fun (w : Fin 1 → N) i ↦ nth (w 0) ((i : ℕ) : N)) fun i ↦
          .nth (.proj 0) (.natCast _)), by simp⟩
    exact Submodel.exists_lt_of_mem_hull hb h h₁

theorem Submodel.le_below (T : Submodel N) : T ≤ T.below := fun x hx ↦
  ⟨x + 1, T.closed₂ (f := fun x y ↦ x + y) (by show_definable) hx T.one_mem, by simp⟩

/-! ### Models without minimal cofinal extensions -/

section

variable (hM : ∀ (L : Type v) [ORingStructure L] (i : M → L), IsMinimalExtension i →
  ¬IsCofinalMap i) (hj : IsElementary j)

include hM

/-- If `M` has no minimal cofinal extension, then no atom of the set of all models between `M` and
`N` is a cofinal extension of `M`. -/
theorem not_le_below_of_isAtom {L : Set.Ici hj.range} (hL : IsAtom L) :
    ¬L.1 ≤ hj.range.below := fun h ↦
  hM L.1 _ (isMinimalExtension_of_isAtom hj hL) fun y ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h y.2
    exact ⟨x, hx⟩

/-- **Corollary 1.4 (a).** If `M` has no minimal cofinal extension, and if `N` is a cofinal
extension of `M`, then the set of all models between `M` and `N` has no atoms. -/
theorem not_isAtom (hcof : IsCofinalMap j) (L : Set.Ici hj.range) : ¬IsAtom L := fun hL ↦
  not_le_below_of_isAtom hM hj hL fun y _ ↦ by
    obtain ⟨x, hx⟩ := hcof y
    exact ⟨j x, ⟨x, rfl⟩, hx⟩

/-- **Corollary 1.4 (b).** If `M` has no minimal cofinal extension, and if there are only finitely
many models between `M` and `N`, then `N` is an end extension of `M`: every element of `N` below an
element of `M` belongs to `M`. -/
theorem mem_range_of_finite [Finite (Set.Ici hj.range)] {y : N} {x : M} (hy : y < j x) :
    y ∈ Set.range j := by
  let L : Set.Ici hj.range := ⟨hj.range.below, hj.range.le_below⟩
  rcases eq_bot_or_exists_atom_le L with h | ⟨A, hA, hAL⟩
  · have h₁ : hj.range.below = hj.range := congrArg Subtype.val h
    exact (SetLike.ext_iff.mp h₁ y).mp ⟨j x, ⟨x, rfl⟩, hy⟩
  · exact absurd hAL (not_le_below_of_isAtom hM hj hA)

/-- The second part of Corollary 1.4 (a): if `N` is a proper cofinal extension of `M`, then there
are infinitely many models between `M` and `N`. -/
theorem infinite_of_isCofinalMap (hcof : IsCofinalMap j) (hne : ¬Function.Surjective j) :
    Infinite (Set.Ici hj.range) := by
  by_contra h
  have := not_infinite_iff_finite.mp h
  refine hne fun y ↦ ?_
  obtain ⟨x, hx⟩ := hcof y
  exact mem_range_of_finite hM hj hx

end

/-! ### The lattice with three atoms -/

/-- Let `f` be a function that is definable over the submodel `T`. We divide `N` into intervals that
grow so fast that `f x` lies in the interval of `x` or in the next one or below. The function `n`
gives the number of the interval, and `c` gives the endpoints. -/
theorem exists_intervals {T : Submodel N} {f : N → N}
    (hf : FunOver T fun v : Fin 1 → N ↦ f (v 0)) : ∃ n c : N → N,
      (FunOver T fun v : Fin 1 → N ↦ n (v 0)) ∧ (FunOver T fun v : Fin 1 → N ↦ c (v 0)) ∧
      (∀ x, x < c (n x + 1)) ∧ ∀ x y, x ≤ y → y < f x → n y = n x ∨ n y = n x + 1 := by
  -- a fast growing function
  obtain ⟨F, hF, hF'⟩ := PredOver.exists_least (K := T) (k := 1)
    (P := fun z v ↦ v 0 < z ∧ ∀ y ≤ v 0, f y ≤ z) (by show_over)
  have hF'' (x : N) : x < F ![x] ∧ ∀ y ≤ x, f y ≤ F ![x] := by
    obtain ⟨s, -, hs⟩ := (hf.mono le_top).exists_code (K := ⊤) (n := x + 1) (by simp)
    refine (hF' ![x] ⟨s + (x + 1), ?_, fun y hy ↦ ?_⟩).1
    · exact lt_of_lt_of_le (by simp) (le_add_left le_rfl)
    · rw [← hs y (lt_succ_iff_le.mpr hy)]
      exact (znth_le _ _).trans (by simp)
  -- the endpoints
  obtain ⟨p, hp, G, hG, hFG⟩ := id hF
  obtain ⟨C, hC, hC0, hCs⟩ := exists_rec (k := 1) (F := fun v : Fin 3 → N ↦ G (v 2 :> ![v 0]))
    (hG.comp (F := fun v : Fin 3 → N ↦ v 2 :> ![v 0]) (.vecCons (.proj 2)
      (.vecCons (.proj 0) .vecEmpty))) (z := fun _ ↦ 0) (by show_definable)
  let c (k : N) : N := C ![k, p]
  have hc : FunOver T fun v : Fin 1 → N ↦ c (v 0) := hC.over (F := fun v ↦ ![v 0, p])
    (.vecCons (.proj 0) (.vecCons (.const hp) .vecEmpty))
  have hcs (k : N) : c (k + 1) = F ![c k] := (hCs k ![p]).trans (hFG _).symm
  have hc' : FunOver ⊤ fun v : Fin 1 → N ↦ c (v 0) := hc.mono le_top
  have hck (k : N) : k ≤ c k := by
    refine PredOver.ind (P := fun k ↦ k ≤ c k) (by show_over) (by simp) (fun k ih ↦ ?_) k
    rw [hcs]
    exact lt_iff_succ_le.mp (ih.trans_lt (hF'' _).1)
  -- the number of the interval
  obtain ⟨n, hn, hn'⟩ := PredOver.exists_least (K := T) (k := 1)
    (P := fun k v ↦ v 0 < c (k + 1)) (by show_over)
  have hn'' (x : N) := hn' ![x] ⟨x, lt_of_lt_of_le (by simp) (hck (x + 1))⟩
  refine ⟨fun x ↦ n ![x], c, hn.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty), hc,
    fun x ↦ (hn'' x).1, fun x y hxy hy ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hn'' x
  obtain ⟨h₃, h₄⟩ := hn'' y
  have h₅ : n ![x] ≤ n ![y] := not_lt.mp fun h ↦ h₂ _ h (hxy.trans_lt h₃)
  have h₆ : n ![y] ≤ n ![x] + 1 := not_lt.mp fun h ↦ h₄ _ h (by
    change y < c (n ![x] + 1 + 1)
    rw [hcs]
    exact hy.trans_le ((hF'' _).2 x (le_of_lt h₁)))
  rcases h₅.eq_or_lt with h | h
  · exact .inl h.symm
  · exact .inr (le_antisymm h₆ (lt_iff_succ_le.mp h))

/-- Let `N` be an end extension of `T`, and let `K₁` and `K₂` be two submodels between `T` and `N`.
Suppose that `K₁` is generated over `T` by `a`, that `a` lies below some element `b` of `K₂`, and
that `b` lies below some element of `K₁`. Then `K₁` and `K₂` have a common element that does not
belong to `T`. (A. Blass, *The intersection of nonstandard models of arithmetic*, J. Symb. Log. 37
(1972), 103–106, has a similar theorem on finitely generated submodels.) -/
theorem exists_mem_inter {T K₁ K₂ : Submodel N} (hend : ∀ x ∈ T, ∀ y < x, y ∈ T) (h₁ : T ≤ K₁)
    (h₂ : T ≤ K₂) {a b z : N} (ha : a ∈ K₁) (haT : a ∉ T) (hK₁ : K₁ ≤ T.hull a) (hb : b ∈ K₂)
    (hab : a ≤ b) (hz : z ∈ K₁) (hbz : b < z) : ∃ x ∈ K₁, x ∈ K₂ ∧ x ∉ T := by
  obtain ⟨f, hf, rfl⟩ := hK₁ hz
  obtain ⟨n, c, hn, hc, hnc, h⟩ := exists_intervals hf
  refine ⟨n a, (hn.mono h₁).mem ha, ?_, fun hna ↦ haT (hend _ (hc.mem (x := n a + 1) ?_) a (hnc a))⟩
  · have hnb : n b ∈ K₂ := (hn.mono h₂).mem hb
    rcases h a b hab hbz with h' | h'
    · rwa [← h']
    · have h₃ := FunOver.mem (f := fun x ↦ x - 1) (by show_over) hnb
      rwa [h', add_sub_self] at h₃
  · exact FunOver.mem (f := fun x ↦ x + 1) (by show_over) hna

/-- The lattice with five elements that consists of a least element, a greatest element and three
elements between them. -/
inductive MThree
  | bot
  | atom (i : Fin 3)
  | top

namespace MThree

instance : PartialOrder MThree where
  le x y := x = bot ∨ y = top ∨ x = y
  le_refl x := .inr (.inr rfl)
  le_trans x y z h h' := by
    rcases h with rfl | rfl | rfl
    · exact .inl rfl
    · rcases h' with h' | h' | h'
      · simp at h'
      · exact .inr (.inl h')
      · exact .inr (.inl h'.symm)
    · exact h'
  le_antisymm x y h h' := by
    rcases h with rfl | rfl | rfl
    · rcases h' with h' | h' | h' <;> simp_all
    · rcases h' with h' | h' | h' <;> simp_all
    · rfl

instance : Finite MThree :=
  Finite.of_surjective (α := Option (Option (Fin 3)))
    (fun | none => bot | some none => top | some (some i) => atom i) fun x ↦ by
      cases x with
      | bot => exact ⟨none, rfl⟩
      | atom i => exact ⟨some (some i), rfl⟩
      | top => exact ⟨some none, rfl⟩

end MThree

/-- **Corollary 1.4 (c).** If `M` has no minimal cofinal extension, then the set of all models
between `M` and `N` is not isomorphic to the lattice with three atoms between a least and a greatest
element. For the proof, `N` is an end extension of `M` by part (b). Then we use a theorem of Gaifman
and, independently, of Paris: this lattice does not come from end extensions. -/
theorem isEmpty_orderIso_mThree
    (hM : ∀ (L : Type v) [ORingStructure L] (i : M → L), IsMinimalExtension i → ¬IsCofinalMap i)
    (hj : IsElementary j) : IsEmpty (Set.Ici hj.range ≃o MThree) := by
  refine ⟨fun e ↦ ?_⟩
  have : Finite (Set.Ici hj.range) := Finite.of_equiv _ e.symm.toEquiv
  have hend : ∀ x ∈ hj.range, ∀ y < x, y ∈ hj.range := by
    rintro _ ⟨x, rfl⟩ y hy
    exact mem_range_of_finite hM hj hy
  -- the three atoms
  let A (i : Fin 3) : Set.Ici hj.range := e.symm (.atom i)
  have hbot : (e.symm .bot).1 = hj.range := by
    refine le_antisymm ?_ (e.symm .bot).2
    have h₁ : e.symm .bot ≤ ⟨hj.range, Set.mem_Ici.mpr le_rfl⟩ := by
      rw [e.symm_apply_le]
      exact .inl rfl
    exact h₁
  have htop : (e.symm .top).1 = ⊤ := by
    refine le_antisymm le_top ?_
    have h₁ : (⟨⊤, Set.mem_Ici.mpr le_top⟩ : Set.Ici hj.range) ≤ e.symm .top := by
      rw [e.le_symm_apply]
      exact .inr (.inl rfl)
    exact h₁
  have hge {i : Fin 3} {L : Set.Ici hj.range} (h : A i ≤ L) : L = A i ∨ L.1 = ⊤ := by
    rw [e.symm_apply_le] at h
    rcases h with h | h | h
    · cases h
    · have h₁ : e.symm .top = L := by rw [← h, e.symm_apply_apply]
      exact .inr (h₁ ▸ htop)
    · exact .inl (by simp only [A]; rw [h, e.symm_apply_apply])
  have hle {i : Fin 3} {L : Set.Ici hj.range} (h : L ≤ A i) : L = A i ∨ L.1 = hj.range := by
    rw [e.le_symm_apply] at h
    rcases h with h | h | h
    · have h₁ : e.symm .bot = L := by rw [← h, e.symm_apply_apply]
      exact .inr (h₁ ▸ hbot)
    · cases h
    · exact .inl (by simp only [A]; rw [← h, e.symm_apply_apply])
  have hne {i k : Fin 3} (h : A i = A k) : i = k := by simpa [A] using h
  -- an atom is generated by each of its new elements
  have hgen {i : Fin 3} {a : N} (ha : a ∈ (A i).1) (haT : a ∉ hj.range) :
      A i = ⟨hj.range.hull a, hj.range.le_hull a⟩ := by
    rcases hle (i := i) (L := ⟨hj.range.hull a, hj.range.le_hull a⟩)
      (Submodel.hull_le (A i).2 ha) with h | h
    · exact h.symm
    · exact absurd ((SetLike.ext_iff.mp h a).mp (Submodel.self_mem_hull _ a)) haT
  have hinter {i k : Fin 3} {x : N} (hi : x ∈ (A i).1) (hk : x ∈ (A k).1) (hx : x ∉ hj.range) :
      i = k := hne ((hgen hi hx).trans (hgen hk hx).symm)
  have hnew (i : Fin 3) : ∃ a ∈ (A i).1, a ∉ hj.range := by
    by_contra! h
    have h₁ : A i = e.symm .bot := Subtype.ext ((le_antisymm h (A i).2).trans hbot.symm)
    simp [A] at h₁
  -- at most one of them is an initial segment of `N`
  have hseg {i k : Fin 3} (hi : (A i).1.below = (A i).1) (hk : (A k).1.below = (A k).1) :
      i = k := by
    obtain ⟨a, ha, haT⟩ := hnew i
    obtain ⟨b, hb, hbT⟩ := hnew k
    rcases lt_or_ge a b with hab | hab
    · exact hinter ha (hk ▸ ⟨b, hb, hab⟩ : a ∈ (A k).1) haT
    · rcases hab.eq_or_lt with rfl | hab
      · exact hinter ha hb haT
      · exact hinter (hi ▸ ⟨a, ha, hab⟩ : b ∈ (A i).1) hb hbT
  have hcof {i : Fin 3} (hi : (A i).1.below ≠ (A i).1) (x : N) : ∃ y ∈ (A i).1, x < y := by
    rcases hge (i := i) (L := ⟨(A i).1.below, (A i).2.trans (A i).1.le_below⟩)
      (A i).1.le_below with h | h
    · exact absurd (congrArg Subtype.val h) hi
    · exact (SetLike.ext_iff.mp h x).mpr (Submodel.mem_top x)
  -- so two of them are cofinal in `N`, and they have a common new element
  obtain ⟨i, k, hik, hi, hk⟩ : ∃ i k : Fin 3, i ≠ k ∧ (A i).1.below ≠ (A i).1 ∧
      (A k).1.below ≠ (A k).1 := by
    by_cases h₀ : (A 0).1.below = (A 0).1
    · exact ⟨1, 2, by decide, fun h ↦ absurd (hseg h₀ h) (by decide),
        fun h ↦ absurd (hseg h₀ h) (by decide)⟩
    · by_cases h₁ : (A 1).1.below = (A 1).1
      · exact ⟨0, 2, by decide, h₀, fun h ↦ absurd (hseg h₁ h) (by decide)⟩
      · exact ⟨0, 1, by decide, h₀, h₁⟩
  obtain ⟨a, ha, haT⟩ := hnew i
  obtain ⟨b, hb, hab⟩ := hcof hk a
  obtain ⟨z, hz, hbz⟩ := hcof hi b
  obtain ⟨x, hxi, hxk, hxT⟩ := exists_mem_inter hend (A i).2 (A k).2 ha haT
    (le_of_eq (congrArg Subtype.val (hgen ha haT))) hb hab.le hz hbz
  exact hik (hinter hxi hxk hxT)

end P0027
