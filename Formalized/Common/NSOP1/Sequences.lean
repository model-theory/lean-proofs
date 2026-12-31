module

public import Formalized.Common.FormulaWithParams
public import Formalized.Common.NSOP1.Entries
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Range

/-!
# Indiscernible sequences in a monster model

* `FirstOrder.Language.isIndiscernibleSeq_iff_sameTypeOver`: a sequence is indiscernible over `C` if
  and only if any two increasing `n`-tuples of its members have the same type over `C`.
* `FirstOrder.Language.IsIndiscernibleSeq.exists_fixes`: automorphisms that move members of an
  indiscernible sequence in an order preserving way.
* `FirstOrder.Language.IsIndiscernibleSeq.exists_extend`: an indiscernible sequence can be extended
  to an indiscernible family over a larger linear order. Up to automorphisms there is only one such
  family (`FirstOrder.Language.IsIndiscernibleSeq.exists_fixes_of_eq`).
* `FirstOrder.Language.IsIndiscernibleSeq.exists_card`: if the formulas `φ(x; cᵢ)`, for an
  indiscernible sequence `c`, have no common solution, then for some `k` no `k` of them have one.
* `FirstOrder.Language.exists_isExtraction`: **extraction.** For each sequence `a` and each small
  set `D` there is a sequence `a'` that is indiscernible over `D`, such that each formula with
  parameters from `D` that is true for `n` members of `a'` in increasing order is true for some `n`
  members of `a` in increasing order.
* `FirstOrder.Language.IsExtraction.exists_strictMono_realize`: the same for formulas about the
  whole sequence. A formula over `D` that is true for `a'` is true for a subsequence of `a`.
* `FirstOrder.Language.IsExtraction.exists_fixes`: if `a` is indiscernible over a small subset `C`
  of `D`, then `a` and `a'` are conjugate over `C`.
* `FirstOrder.Language.exists_forall_conjOver`: compactness for the statement that there is a tuple
  `a'` such that `a', bᵢ` has the type of `a, b₀` for all members of a sequence `b`.
* `FirstOrder.Language.IsIndiscernibleSeq.exists_fixes_of_forall_exists`: under this condition an
  indiscernible sequence `b` has a copy that starts with `b₀` and is indiscernible over `a`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {C D : Set 𝕄} {γ : Type u₁}
  {δ : Type u₂} {I : Type u₃} [LinearOrder I] {a : I → γ → 𝕄}

/-! ### Increasing sequences of natural numbers -/

/-- A finite increasing sequence of natural numbers can be continued. -/
theorem exists_strictMono_extend {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i : Fin n, g i = f i := by
  refine ⟨fun i => if hi : i < n then f ⟨i, hi⟩ else i + Finset.univ.sup f + 1, fun i j hij => ?_,
    fun i => by simp⟩
  dsimp only
  split_ifs with hi hj hj
  · exact hf hij
  · have := Finset.le_sup (f := f) (Finset.mem_univ ⟨i, hi⟩)
    omega
  · omega
  · omega

/-- For each finite subset of a linear order there is a map to the natural numbers that is strictly
increasing on this subset. -/
theorem exists_strictMonoOn_nat {F : Set I} (hF : F.Finite) : ∃ q : I → ℕ, StrictMonoOn q F := by
  classical
  refine ⟨fun x => (hF.toFinset.filter (· < x)).card, fun x hx y _ hxy =>
    Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)⟩
  · exact Finset.monotone_filter_right _ fun z _ hz => lt_trans hz hxy
  · simpa using ⟨hx, hxy⟩
  · simp

/-! ### Indiscernible sequences -/

/-- Let `x` and `x'` have the same type over `C`. Suppose that the families `y` and `y'` consist of
corresponding members of `x` and `x'` and of elements of `C`, and that each element of `D` lies in
`C` or occurs at the same place in `x` and in `x'`. Then `y` and `y'` have the same type over `D`.
-/
theorem SameTypeOver.of_forall_exists {α : Type*} {β : Type*} {x x' : α → 𝕄} {y y' : β → 𝕄}
    (h : L.SameTypeOver C x x')
    (hy : ∀ i, (∃ j, x j = y i ∧ x' j = y' i) ∨ y i ∈ C ∧ y' i = y i)
    (hD : ∀ d ∈ D, (∃ j, x j = d ∧ x' j = d) ∨ d ∈ C) : L.SameTypeOver D y y' := by
  have key (i : β ⊕ D) : ∃ j : α ⊕ C, Sum.elim x (↑) j = Sum.elim y ((↑) : D → 𝕄) i ∧
      Sum.elim x' (↑) j = Sum.elim y' ((↑) : D → 𝕄) i := by
    rcases i with i | d
    · rcases hy i with ⟨j, hj⟩ | ⟨hi, hi'⟩
      exacts [⟨.inl j, hj⟩, ⟨.inr ⟨y i, hi⟩, rfl, hi'.symm⟩]
    · rcases hD d d.2 with ⟨j, hj⟩ | hd
      exacts [⟨.inl j, hj⟩, ⟨.inr ⟨d, hd⟩, rfl, rfl⟩]
  choose ρ hρ hρ' using key
  have := SameType.comp h ρ
  rwa [(funext hρ : Sum.elim x (↑) ∘ ρ = _), (funext hρ' : Sum.elim x' (↑) ∘ ρ = _)] at this

/-- A sequence is indiscernible over `C` if and only if any two increasing `n`-tuples of its members
have the same type over `C`. -/
theorem isIndiscernibleSeq_iff_sameTypeOver : L.IsIndiscernibleSeq C a ↔
    ∀ (n : ℕ) (f f' : Fin n → I), StrictMono f → StrictMono f' →
      L.SameTypeOver C (fun x : Fin n × γ => a (f x.1) x.2) fun x => a (f' x.1) x.2 :=
  forall₅_congr fun _ _ _ _ _ => sameTypeOver_iff_withConstants.symm

namespace IsIndiscernibleSeq

theorem mono (ha : L.IsIndiscernibleSeq D a) (h : C ⊆ D) : L.IsIndiscernibleSeq C a :=
  ha.mono_params h

/-- An automorphism maps indiscernible sequences to indiscernible sequences. -/
theorem image (ha : L.IsIndiscernibleSeq C a) (σ : 𝕄 ≃[L] 𝕄) :
    L.IsIndiscernibleSeq (σ '' C) fun i => σ ∘ a i :=
  ha.congr_equiv σ

/-- The sequence of the subtuples. -/
theorem comp_right (ha : L.IsIndiscernibleSeq C a) (g : δ → γ) :
    L.IsIndiscernibleSeq C fun i => a i ∘ g :=
  isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' =>
    (isIndiscernibleSeq_iff_sameTypeOver.1 ha n f f' hf hf').of_forall_exists
      (fun x => .inl ⟨(x.1, g x.2), rfl, rfl⟩) fun _ => .inr

/-- The sequence of the tuples `c, aᵢ` with a constant part `c`. -/
theorem sumElim_const {c : δ → 𝕄} (ha : L.IsIndiscernibleSeq (C ∪ range c) a) :
    L.IsIndiscernibleSeq C fun i => Sum.elim c (a i) := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' =>
    (isIndiscernibleSeq_iff_sameTypeOver.1 ha n f f' hf hf').of_forall_exists ?_
      fun _ hd => .inr (.inl hd)
  rintro ⟨l, j | k⟩
  · exact .inr ⟨.inr ⟨j, rfl⟩, rfl⟩
  · exact .inl ⟨(l, k), rfl, rfl⟩

/-- If the sequence of the tuples `c, aᵢ` with a constant part `c` is indiscernible, then the
sequence of the `aᵢ` is indiscernible over `c`. -/
theorem of_sumElim_const {c : δ → 𝕄} (ha : L.IsIndiscernibleSeq C fun i => Sum.elim c (a i)) :
    L.IsIndiscernibleSeq (C ∪ range c) a := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  rcases n with _ | n
  · rw [Subsingleton.elim f f']
    exact .refl _ _
  refine (isIndiscernibleSeq_iff_sameTypeOver.1 ha _ f f' hf hf').of_forall_exists
    (fun x => .inl ⟨(x.1, .inr x.2), rfl, rfl⟩) ?_
  rintro _ (hd | ⟨j, rfl⟩)
  · exact .inr hd
  · exact .inl ⟨(0, .inl j), rfl, rfl⟩

/-- The end of a sequence is indiscernible over the beginning. -/
theorem tail {a : ℕ → γ → 𝕄} (ha : L.IsIndiscernibleSeq C a) (k : ℕ) :
    L.IsIndiscernibleSeq (C ∪ entries a (Iio k)) fun i => a (k + i) := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  let e (f : Fin n → ℕ) : Fin n ⊕ Fin k → ℕ := Sum.elim (fun l => k + f l) (↑)
  have he (j j' : Fin n ⊕ Fin k) : e f j < e f j' ↔ e f' j < e f' j' := by
    rcases j with l | i <;> rcases j' with l' | i' <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr, add_lt_add_iff_left, hf.lt_iff_lt, hf'.lt_iff_lt]
    all_goals omega
  refine (ha.sameTypeOver he).of_forall_exists (fun x => .inl ⟨(.inl x.1, x.2), rfl, rfl⟩) ?_
  rintro _ (hd | ⟨i, hi, j, rfl⟩)
  · exact .inr hd
  · exact .inl ⟨(.inr ⟨i, hi⟩, j), rfl, rfl⟩

/-- The blocks of `N` consecutive members of an indiscernible sequence form an indiscernible
sequence. -/
theorem blocks {a : ℕ → γ → 𝕄} (ha : L.IsIndiscernibleSeq C a) (N : ℕ) :
    L.IsIndiscernibleSeq C fun j (x : Fin N × γ) => a (j * N + x.1) x.2 := by
  have key {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
      StrictMono fun x : Fin n ×ₗ Fin N => f (ofLex x).1 * N + (ofLex x).2 := by
    intro x y hxy
    rcases Prod.Lex.lt_iff.1 hxy with h | ⟨h, h'⟩
    · have h₁ := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (hf h))
      have h₂ := (ofLex x).2.2
      rw [Nat.succ_mul] at h₁
      dsimp only
      omega
    · simpa [h] using h'
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  have := ha.sameTypeOver fun (x y : Fin n ×ₗ Fin N) =>
    (key hf).lt_iff_lt (a := x) (b := y) |>.trans (key hf').lt_iff_lt.symm
  exact this.of_forall_exists (fun x => .inl ⟨(toLex (x.1, x.2.1), x.2.2), rfl, rfl⟩) fun _ => .inr

/-- A family that is indiscernible over each member of an increasing sequence of sets is
indiscernible over the union. -/
theorem iUnion_of_monotone {P : ℕ → Set 𝕄} (hP : Monotone P)
    (h : ∀ l, L.IsIndiscernibleSeq (P l) a) : L.IsIndiscernibleSeq (⋃ l, P l) a := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' =>
    SameType.of_forall_imp fun φ hφ => ?_
  obtain ⟨r, m, p, d, φ', -, -, hφ'⟩ := φ.exists_fin_sum
  -- the finitely many parameters are contained in one of the sets
  obtain ⟨l, hd⟩ := exists_forall_mem_of_monotone hP fun i => (d i).2
  have key := (isIndiscernibleSeq_iff_sameTypeOver.1 (h l) n f f' hf hf').realize_iff
    (φ'.relabel (Sum.map p id)) (fun i => (d i : 𝕄)) hd
  simp only [Formula.realize_relabel, Sum.elim_comp_map] at key
  rw [hφ'] at hφ ⊢
  exact key.1 hφ

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- Let `a` be a sequence of small tuples that is indiscernible over the small set `C`. If the small
families `e` and `e'` of indices are ordered in the same way, then an automorphism over `C` maps the
corresponding families of members of `a` to each other. -/
theorem exists_fixes (ha : L.IsIndiscernibleSeq C a) [SmallerThan κ C] [SmallerThan κ γ]
    {J : Type u₂} [SmallerThan κ J] {e e' : J → I} (he : ∀ j j', e j < e j' ↔ e' j < e' j') :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ j, σ ∘ a (e j) = a (e' j) := by
  obtain ⟨σ, hσ, h⟩ := conjOver_iff_sameTypeOver.2 (ha.sameTypeOver he)
  exact ⟨σ, hσ, fun j => funext fun k => congr_fun h (j, k)⟩

/-- All members of an indiscernible sequence are conjugate. -/
theorem conjOver (ha : L.IsIndiscernibleSeq C a) [SmallerThan κ C] [SmallerThan κ γ] (i j : I) :
    L.ConjOver C (a i) (a j) := by
  obtain ⟨σ, hσ, h⟩ := ha.exists_fixes (e := fun _ : Unit => i) (e' := fun _ => j) (by simp)
  exact ⟨σ, hσ, h ()⟩

/-- **Compactness.** Let `c` be an indiscernible sequence such that no tuple satisfies all formulas
`φ(x; cᵢ)`. Then for some number `k` no tuple satisfies `k` of these formulas. -/
theorem exists_card [SmallerThan κ C] {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {c : ℕ → Fin m → 𝕄} (hc : L.IsIndiscernibleSeq C c)
    (h : ¬ ∃ a, ∀ i, φ.Realize (Sum.elim a (c i))) :
    ∃ k, ∀ s : Finset ℕ, s.card = k → ¬ ∃ a, ∀ i ∈ s, φ.Realize (Sum.elim a (c i)) := by
  obtain ⟨k, hk⟩ : ∃ k, ¬ ∃ a, ∀ i < k, φ.Realize (Sum.elim a (c i)) := by
    by_contra! H
    exact h (exists_forall_realize_of_forall_lt H)
  refine ⟨k, fun s hs ⟨a, ha⟩ => hk ?_⟩
  -- an automorphism maps the members with indices in `s` to the first `k` members
  obtain ⟨σ, -, hσ⟩ := hc.exists_fixes (e := s.orderEmbOfFin hs) (e' := fun i : Fin k => (i : ℕ))
    (by simp)
  refine ⟨σ ∘ a, fun i hi => ?_⟩
  have := (σ.sameType _ φ).1 (ha (s.orderEmbOfFin hs ⟨i, hi⟩) (s.orderEmbOfFin_mem hs _))
  rwa [Sum.comp_elim, hσ] at this

/-! ### Families over a linear order -/

variable [SmallerThan κ C] [SmallerThan κ γ] {g : ℕ → I}

/-- Let `a` be a family of small tuples that is indiscernible over the small set `C`, and let
`g 0 < g 1 < …` be indices. If the map `q` is strictly increasing on the small set `F` of indices,
then the members with indices in `F` are conjugate over `C` to the corresponding members of the
sequence `a (g 0), a (g 1), …`. -/
theorem exists_fixes_of_strictMonoOn (ha : L.IsIndiscernibleSeq C a) (hg : StrictMono g) {F : Set I}
    [SmallerThan κ F] {q : I → ℕ} (hq : StrictMonoOn q F) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ x ∈ F, ∀ k, σ (a (g (q x)) k) = a x k := by
  obtain ⟨σ, hσ, h⟩ := ha.exists_fixes (J := F) (e := fun x => g (q x)) (e' := fun x => x)
    fun x y => hg.lt_iff_lt.trans (hq.lt_iff_lt x.2 y.2)
  exact ⟨σ, hσ, fun x hx k => congr_fun (h ⟨x, hx⟩) k⟩

variable [SmallerThan κ I]

/-- Let `g` be a strictly increasing map from the natural numbers to the small linear order `I`.
Each sequence `a` of small tuples that is indiscernible over the small set `C` can be extended to a
family with `I` as its set of indices that is indiscernible over `C`. -/
theorem exists_extend {a : ℕ → γ → 𝕄} (ha : L.IsIndiscernibleSeq C a) (hg : StrictMono g) :
    ∃ e : I → γ → 𝕄, L.IsIndiscernibleSeq C e ∧ ∀ i, e (g i) = a i := by
  classical
  obtain ⟨b, hb, hba, -⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_isIndiscernibleSeq
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ C) (SmallerThan.lift_mk_lt κ γ) a
    (SmallerThan.lift_mk_lt κ I)
  -- the members of `b` with indices `g i` have the type of the given sequence
  obtain ⟨σ, hσ, h⟩ : L.ConjOver C (fun p : ℕ × γ => b (g p.1) p.2) fun p => a p.1 p.2 := by
    refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
    let φ' : L.Formula (Fin m ⊕ (I × γ)) :=
      φ.relabel (Sum.elim (fun i => .inr (g (f i).1, (f i).2)) .inl)
    have hφ' (x : I → γ → 𝕄) : (φ'.withParams fun i => ⟨d i, hd i⟩).Realize
        (fun p : I × γ => x p.1 p.2) ↔
          φ.Realize (Sum.elim (fun i => x (g (f i).1) (f i).2) d) := by
      rw [Formula.realize_withParams, Formula.realize_relabel, Sum.comp_elim]
      rfl
    obtain ⟨h, hh, hr⟩ := hba _ (Finset.univ.image fun i => g (f i).1) ((hφ' b).2 hφ)
    obtain ⟨τ, hτ, hτa⟩ := ha.exists_fixes (e := fun i => h (g (f i).1)) (e' := fun i => (f i).1)
      fun i j => (hh.lt_iff_lt (by simp) (by simp)).trans hg.lt_iff_lt
    have := (τ.sameType _ φ).1 ((hφ' fun x => a (h x)).1 hr)
    rw [Sum.comp_elim, hτ.comp_eq hd] at this
    convert this using 2
    exact funext fun i => (congr_fun (hτa i) (f i).2).symm
  exact ⟨fun x => σ ∘ b x, by simpa only [hσ.image_eq] using hb.image σ,
    fun i => funext fun k => congr_fun h (i, k)⟩

/-- Let `e` and `e'` be small families of small tuples that are indiscernible over the small set `C`
and have the same linear order as their set of indices. If they agree on an infinite increasing
sequence of indices, then they are conjugate over `C`. -/
theorem exists_fixes_of_eq {e e' : I → γ → 𝕄} (he : L.IsIndiscernibleSeq C e)
    (he' : L.IsIndiscernibleSeq C e') (hg : StrictMono g) (h : ∀ i, e (g i) = e' (g i)) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ x, σ ∘ e x = e' x := by
  refine conjOver_prod_iff.1 (conjOver_of_forall_realize fun n m φ f d hd hφ => ?_)
  obtain ⟨q, hq⟩ := exists_strictMonoOn_nat (finite_range fun i => (f i).1)
  obtain ⟨σ, hσ, hσe⟩ := he.exists_fixes_of_strictMonoOn hg hq
  obtain ⟨τ, hτ, hτe⟩ := he'.exists_fixes_of_strictMonoOn hg hq
  have := ((τ.comp σ.symm).sameType _ φ).1 hφ
  rw [Sum.comp_elim, (hτ.comp hσ.symm).comp_eq hd] at this
  convert this using 2
  funext i
  have hi : (f i).1 ∈ range fun i => (f i).1 := mem_range_self i
  simp only [Function.comp_apply, Equiv.comp_apply]
  rw [← hσe _ hi, Equiv.symm_apply_apply, h, hτe _ hi]

/-- Let the members of the family `e` with indices in the set `S` be indiscernible over `C`, and let
`T` and `W` be subsets of `S` such that all elements of `T` are smaller than all elements of `W`.
Then the members with indices in `T` are indiscernible over `C` together with the members with
indices in `W`. -/
theorem restrict_union_entries {e : I → γ → 𝕄} {S T W : Set I}
    (h : L.IsIndiscernibleSeq C fun x : S => e x) (hT : T ⊆ S) (hW : W ⊆ S)
    (hTW : ∀ x ∈ T, ∀ y ∈ W, x < y) :
    L.IsIndiscernibleSeq (C ∪ entries e W) fun x : T => e x := by
  have : SmallerThan κ W := .of_injective _ Subtype.val_injective
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  obtain ⟨σ, hσ, hσe⟩ := h.exists_fixes (J := Fin n ⊕ W)
    (e := Sum.elim (fun i => ⟨f i, hT (f i).2⟩) fun y => ⟨y, hW y.2⟩)
    (e' := Sum.elim (fun i => ⟨f' i, hT (f' i).2⟩) fun y => ⟨y, hW y.2⟩) (by
      rintro (i | x) (j | y)
      · exact hf.lt_iff_lt.trans hf'.lt_iff_lt.symm
      · exact iff_of_true (hTW _ (f i).2 _ y.2) (hTW _ (f' i).2 _ y.2)
      · exact iff_of_false (hTW _ (f j).2 _ x.2).not_gt (hTW _ (f' j).2 _ x.2).not_gt
      · exact Iff.rfl)
  refine ConjOver.sameTypeOver ⟨σ, hσ.union ?_, funext fun p => congr_fun (hσe (.inl p.1)) p.2⟩
  rintro _ ⟨y, hy, k, rfl⟩
  exact congr_fun (hσe (.inr ⟨y, hy⟩)) k

end IsIndiscernibleSeq

/-! ### Extraction -/

variable (L) in
/-- The sequence `a'` arises from the sequence `a` by **extraction** over the set `D`: it is
indiscernible over `D`, and each formula with parameters from `D` that is true for `n` members of
`a'` in increasing order is true for some `n` members of `a` in increasing order. -/
structure IsExtraction (D : Set 𝕄) (a a' : ℕ → γ → 𝕄) : Prop where
  isIndiscernibleSeq : L.IsIndiscernibleSeq D a'
  exists_realize ⦃m n : ℕ⦄ (φ : L.Formula (Fin m ⊕ (Fin n × γ))) {d : Fin m → 𝕄}
    (hd : ∀ i, d i ∈ D) {f : Fin n → ℕ} (hf : StrictMono f)
    (h : φ.Realize (Sum.elim d fun p => a' (f p.1) p.2)) :
    ∃ g : Fin n → ℕ, StrictMono g ∧ φ.Realize (Sum.elim d fun p => a (g p.1) p.2)

section Extraction

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] {a a' : ℕ → γ → 𝕄}

include κ

variable (L) in
/-- **Extraction.** From each sequence of small tuples one can extract a sequence that is
indiscernible over a given small set. -/
theorem exists_isExtraction (a : ℕ → γ → 𝕄) (D : Set 𝕄) [SmallerThan κ D] [SmallerThan κ γ] :
    ∃ a', L.IsExtraction D a a' := by
  obtain ⟨a', ha', h, -⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_isIndiscernibleSeq
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ D) (SmallerThan.lift_mk_lt κ γ) a (I := ℕ)
    (SmallerThan.lift_mk_lt κ ℕ)
  refine ⟨a', ha', fun m n φ d hd f hf hφ => ?_⟩
  obtain ⟨g, hg, hgφ⟩ := h ((φ.withParams fun i => ⟨d i, hd i⟩).relabel fun p => (f p.1, p.2))
    (Finset.univ.image f) (by rwa [Formula.realize_relabel, Formula.realize_withParams])
  rw [Formula.realize_relabel, Formula.realize_withParams] at hgφ
  exact ⟨g ∘ f, fun i j hij => hg (by simp) (by simp) (hf hij), hgφ⟩

namespace IsExtraction

variable {X Y : Set 𝕄}

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- The defining property of an extraction for formulas about the whole sequence, with a tuple of
parameters of any length: if such a formula is true for `a'`, then it is true for a subsequence of
`a`. -/
theorem exists_strictMono_realize (h : L.IsExtraction D a a') (φ : L.Formula (δ ⊕ (ℕ × γ)))
    {d : δ → 𝕄} (hd : ∀ i, d i ∈ D) (hφ : φ.Realize (Sum.elim d fun p => a' p.1 p.2)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ φ.Realize (Sum.elim d fun p => a (g p.1) p.2) := by
  obtain ⟨m, n, s, t, φ', -, -, hφ'⟩ := φ.exists_fin_sum
  -- only members of the sequence with a number smaller than `N` occur in the formula
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, (t i).1 < N := ⟨Finset.univ.sup (fun i => (t i).1) + 1, fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (t i).1) (Finset.mem_univ i))⟩
  let ψ : L.Formula (Fin m ⊕ (Fin N × γ)) :=
    φ'.relabel (Sum.map id fun i => (⟨(t i).1, hN i⟩, (t i).2))
  have key (b : ℕ → γ → 𝕄) (g : Fin N → ℕ) (g' : ℕ → ℕ) (hg : ∀ i : Fin N, g' i = g i) :
      ψ.Realize (Sum.elim (d ∘ s) fun p => b (g p.1) p.2) ↔
        φ.Realize (Sum.elim d fun p => b (g' p.1) p.2) := by
    rw [hφ' 𝕄, Formula.realize_relabel, Sum.elim_comp_map]
    simp only [← hg]
    exact Iff.rfl
  obtain ⟨g, hg, hgψ⟩ := h.exists_realize ψ (fun i => hd (s i)) Fin.val_strictMono
    ((key a' _ id fun _ => rfl).2 hφ)
  obtain ⟨g', hg', hgg'⟩ := exists_strictMono_extend hg
  exact ⟨g', hg', (key a g g' hgg').1 hgψ⟩

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- The main step for the theorems on independence below. Let `φ(u; b)` be true, where `u` consists
of elements of `X ⊆ D` and entries of the `a' l` with `l ∈ s`, and `b` consists of elements of
`Y ⊆ D` and entries of the `a' l` with `l ∈ t`. If we replace each `a' l` by `a (g l)`, for a
suitable increasing function `g`, then `u` and `b` become tuples `u'` and `b'` such that
`φ(u'; b')` is true. An automorphism that fixes `Y` and maps `a (g l)` to `a' l` for all `l ∈ t`
maps `b'` to `b`. -/
theorem exists_realize_entries (h : L.IsExtraction D a a') {α : Type*} {β : Type*}
    {φ : L.Formula (α ⊕ β)} {u : α → 𝕄} {b : β → 𝕄} {s t : Set ℕ} (hX : X ⊆ D) (hY : Y ⊆ D)
    (hu : ∀ i, u i ∈ X ∪ entries a' s) (hb : ∀ i, b i ∈ Y ∪ entries a' t)
    (hφ : φ.Realize (Sum.elim u b)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ (u' : α → 𝕄) (b' : β → 𝕄), φ.Realize (Sum.elim u' b') ∧
      (∀ i, u' i ∈ X ∪ entries a (g '' s)) ∧ (∀ i, b' i ∈ Y ∪ entries a (g '' t)) ∧
      ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes Y → (∀ l ∈ t, σ ∘ a (g l) = a' l) → σ ∘ b' = b := by
  let v (c : ℕ → γ → 𝕄) : D ⊕ (ℕ × γ) → 𝕄 := Sum.elim (↑) fun p => c p.1 p.2
  have hu' (i : α) : ∃ j, v a' j = u i ∧ ∀ g : ℕ → ℕ, v (a ∘ g) j ∈ X ∪ entries a (g '' s) := by
    rcases hu i with hi | ⟨l, hl, k, hk⟩
    · exact ⟨.inl ⟨u i, hX hi⟩, rfl, fun _ => .inl hi⟩
    · exact ⟨.inr (l, k), hk, fun g => .inr ⟨g l, mem_image_of_mem g hl, k, rfl⟩⟩
  have hb' (i : β) : ∃ j, v a' j = b i ∧ ∀ g : ℕ → ℕ, v (a ∘ g) j ∈ Y ∪ entries a (g '' t) ∧
      ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes Y → (∀ l ∈ t, σ ∘ a (g l) = a' l) → σ (v (a ∘ g) j) = b i := by
    rcases hb i with hi | ⟨l, hl, k, hk⟩
    · exact ⟨.inl ⟨b i, hY hi⟩, rfl, fun _ => ⟨.inl hi, fun σ hσ _ => hσ _ hi⟩⟩
    · exact ⟨.inr (l, k), hk, fun g => ⟨.inr ⟨g l, mem_image_of_mem g hl, k, rfl⟩,
        fun σ _ hσ => (congr_fun (hσ l hl) k).trans hk⟩⟩
  choose ρ hρ hρ' using hu'
  choose τ hτ hτ' using hb'
  obtain ⟨g, hg, hgφ⟩ := h.exists_strictMono_realize (φ.relabel (Sum.elim ρ τ))
    (d := ((↑) : D → 𝕄)) (fun d => d.2) (by
      rw [Formula.realize_relabel, Sum.comp_elim]
      rwa [(funext hρ : v a' ∘ ρ = u), (funext hτ : v a' ∘ τ = b)])
  rw [Formula.realize_relabel, Sum.comp_elim] at hgφ
  exact ⟨g, hg, _, _, hgφ, fun i => hρ' i g, fun i => (hτ' i g).1, fun σ hσ hσ' =>
    funext fun i => (hτ' i g).2 σ hσ hσ'⟩

/-- If the sequence `a` is indiscernible over a small subset `C` of `D`, then `a` and `a'` are
conjugate over `C`. -/
theorem exists_fixes (h : L.IsExtraction D a a') (ha : L.IsIndiscernibleSeq C a) (hCD : C ⊆ D)
    [SmallerThan κ C] [SmallerThan κ γ] : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ i, σ ∘ a i = a' i := by
  obtain ⟨σ, hσ, hσa⟩ : L.ConjOver C (fun p : ℕ × γ => a p.1 p.2) fun p => a' p.1 p.2 := by
    refine conjOver_iff_sameTypeOver.2 (SameType.of_forall_imp fun φ hφ => ?_).symm
    obtain ⟨g, hg, hgφ⟩ := h.exists_strictMono_realize (φ.relabel Sum.swap) (d := ((↑) : C → 𝕄))
      (fun c => hCD c.2) (by rwa [Formula.realize_relabel, Sum.elim_swap])
    rw [Formula.realize_relabel, Sum.elim_swap] at hgφ
    exact (ha.sameTypeOver (e := id) (e' := g) (fun _ _ => hg.lt_iff_lt.symm) φ).2 hgφ
  exact ⟨σ, hσ, fun i => funext fun k => congr_fun hσa (i, k)⟩

/-- If all members of `a` have the same type over a small subset `C` of `D`, then the members of
`a'` have this type over `C`. -/
theorem conjOver (h : L.IsExtraction D a a') {c : γ → 𝕄} (ha : ∀ i, L.ConjOver C c (a i))
    (hCD : C ⊆ D) [SmallerThan κ C] [SmallerThan κ γ] (i : ℕ) : L.ConjOver C c (a' i) := by
  refine conjOver_iff_sameTypeOver.2 (SameType.of_forall_imp fun φ hφ => ?_).symm
  obtain ⟨g, -, hgφ⟩ := h.exists_strictMono_realize (d := ((↑) : C → 𝕄))
    (φ.relabel (Sum.elim (fun k => .inr (i, k)) .inl)) (fun c => hCD c.2)
    (by rwa [Formula.realize_relabel, Sum.comp_elim])
  rw [Formula.realize_relabel, Sum.comp_elim] at hgφ
  exact ((ha (g i)).sameTypeOver φ).2 hgφ

end IsExtraction

/-! ### Compactness for a tuple and a sequence -/

variable [SmallerThan κ D] [SmallerThan κ γ]

/-- **Compactness.** Let `a` and `b₀, b₁, …` be small tuples, and let `D` be a small set. Suppose
that for each formula `φ(x; b₀)` with additional parameters from `D` that is true for a finite
subtuple of `a` the formulas `φ(x; bᵢ)` have a common solution. Then there is a tuple `a'` such that
`a', bᵢ` is conjugate to `a, b₀` over `D` for all `i`. -/
theorem exists_forall_conjOver [SmallerThan κ δ] {a : δ → 𝕄} {b : ℕ → γ → 𝕄}
    (h : ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (f : Fin n → δ) (g : Fin m → D ⊕ γ),
      φ.Realize (Sum.elim (a ∘ f) (Sum.elim (↑) (b 0) ∘ g)) →
        ∃ x, ∀ i, φ.Realize (Sum.elim x (Sum.elim (↑) (b i) ∘ g))) :
    ∃ a' : δ → 𝕄, ∀ i, L.ConjOver D (Sum.elim a (b 0)) (Sum.elim a' (b i)) := by
  classical
  -- the formulas that are true for `a`, `D` and `b₀`, with `bᵢ` in place of `b₀`
  let I := ℕ × {φ : L.Formula (δ ⊕ (D ⊕ γ)) // φ.Realize (Sum.elim a (Sum.elim (↑) (b 0)))}
  let χ (p : I) : L.Formula (δ ⊕ (D ⊕ (ℕ × γ))) :=
    p.2.1.relabel (Sum.map id (Sum.map id fun k => (p.1, k)))
  have hχ (p : I) (x : δ → 𝕄) :
      (χ p).Realize (Sum.elim x (Sum.elim (↑) fun q : ℕ × γ => b q.1 q.2)) ↔
        p.2.1.Realize (Sum.elim x (Sum.elim (↑) (b p.1))) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_map]
    rfl
  obtain ⟨a', ha'⟩ : ∃ x : δ → 𝕄, ∀ p, (χ p).Realize
      (Sum.elim x (Sum.elim (↑) fun q : ℕ × γ => b q.1 q.2)) := by
    refine exists_forall_realize_of_finset fun s => ?_
    -- finitely many of these formulas give one formula in finitely many variables
    obtain ⟨n, m, f, g, φ, hf, -, hφ⟩ := (Formula.iInf fun p : s => p.1.2.1).exists_fin_sum
    obtain ⟨x, hx⟩ := h φ f g ((hφ 𝕄 _ _).1 (Formula.realize_iInf.2 fun p => p.1.2.2))
    refine ⟨Function.extend f x a, fun p hp => (hχ p _).2 (Formula.realize_iInf.1
      ((hφ 𝕄 _ (Sum.elim (↑) (b p.1))).2 ?_) ⟨p, hp⟩)⟩
    rw [Function.extend_comp hf]
    exact hx p.1
  refine ⟨a', fun i => conjOver_iff_sameTypeOver.2 ?_⟩
  have h₁ : L.SameType (Sum.elim a (Sum.elim ((↑) : D → 𝕄) (b 0)))
      (Sum.elim a' (Sum.elim ((↑) : D → 𝕄) (b i))) :=
    SameType.of_forall_imp fun φ hφ => (hχ (i, ⟨φ, hφ⟩) a').1 (ha' _)
  have h₂ := h₁.comp (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (Sum.inr ∘ Sum.inl))
  simp only [Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr] at h₂
  exact h₂

/-- Let `b₀, b₁, …` be an indiscernible sequence over `D`. Suppose that for each formula over `D`
that is true for a tuple from `A` and for `b₀` there is a tuple that satisfies this formula together
with each `bᵢ`. Then an automorphism over `D` and `b₀` maps the sequence to one that is
indiscernible over `D ∪ A`. -/
theorem IsIndiscernibleSeq.exists_fixes_of_forall_exists {A : Set 𝕄} [SmallerThan κ A]
    {b : ℕ → γ → 𝕄} (hb : L.IsIndiscernibleSeq D b)
    (h : ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin n → 𝕄) (g : Fin m → D ⊕ γ),
      (∀ i, a i ∈ A) → φ.Realize (Sum.elim a (Sum.elim (↑) (b 0) ∘ g)) →
        ∃ x, ∀ i, φ.Realize (Sum.elim x (Sum.elim (↑) (b i) ∘ g))) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (D ∪ range (b 0)) ∧
      L.IsIndiscernibleSeq (D ∪ A) fun i => σ ∘ b i := by
  -- there is a copy `x` of `A` such that `x, bᵢ` has the type of `A, b₀` over `D` for all `i`
  obtain ⟨x, hx⟩ := exists_forall_conjOver (D := D) (a := ((↑) : A → 𝕄)) (b := b)
    fun n m φ f g => h φ (fun i => f i) g fun i => (f i).2
  -- we extract a sequence `b'` from `b` over `D` and `x`, and we move `x, b'₀` to `A, b₀`
  obtain ⟨b', hb'⟩ := exists_isExtraction L b (D ∪ range x)
  obtain ⟨ρ, hρ, hρb⟩ := hb'.exists_fixes hb subset_union_left
  have h₀ : L.ConjOver (D ∪ range x) (b 0) (b' 0) := hb'.conjOver
    (fun i => conjOver_sumElim_left_iff.1 ((hx 0).symm.trans (hx i))) Subset.rfl 0
  obtain ⟨τ, hτ, hτb⟩ := ((hx 0).trans (conjOver_sumElim_left_iff.2 h₀)).symm
  rw [Sum.comp_elim, Sum.elim_eq_iff] at hτb
  refine ⟨τ.comp ρ, (hτ.comp hρ).union (Equiv.fixes_range_iff.2 ?_), ?_⟩
  · rw [Equiv.comp_comp, hρb, hτb.2]
  · have := hb'.isIndiscernibleSeq.image τ
    rw [image_union, hτ.image_eq, ← range_comp, hτb.1, Subtype.range_coe] at this
    simpa only [Equiv.comp_comp, hρb] using this

end Extraction

end FirstOrder.Language
