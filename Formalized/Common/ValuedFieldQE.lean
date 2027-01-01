module

public import Formalized.Common.ValuedFieldEmbedding
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import TauCeti.ModelTheory.QuantifierElimination
import Formalized.Common.ValuedExtension
import TauCeti.ModelTheory.QuantifierElimination.Embeddings
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import Formalized.Vendor.TauCeti.ModelTheory.Supplement

/-!
# Quantifier elimination for algebraically closed valued fields

Every formula of the language of valued fields (the language of rings with a symbol for the
divisibility `x ∣ y`, that is `v y ≤ v x`) is equivalent to a quantifier-free formula in all
algebraically closed fields with a nontrivial valuation. There is no condition on the
characteristics of the field and of its residue field.

* `ValuationSubring.exists_valuation_add_eq_max`: for finitely many elements `f` of an algebraically
  closed valued field there is a unit `u` such that `v (u + f) = max 1 (v f)` for all of them.
* `ValuationSubring.exists_valuation_between`: the value group is dense.
* `ValuationSubring.exists_forall_eval₂_iff`: the main step. Let `E` be an algebraically closed
  valued field with embeddings in two valued fields `M` and `N`, where `N` is algebraically closed
  with a nontrivial valuation. For finitely many pairs `(P, Q)` of polynomials over `E` and every
  `b` in `M` there is a `c` in `N` such that `v (P b) ≤ v (Q b)` if and only if
  `v (P c) ≤ v (Q c)` for all these pairs.
* `ValuationSubring.exists_isQF_realize_iff`: quantifier elimination.

Quantifier elimination for these fields is a theorem of A. Robinson. Other forms of it, with sorts
for the value group and for the residue field, are in D. Haskell, E. Hrushovski and D. Macpherson,
*Definable sets in algebraically closed valued fields: elimination of imaginaries*, J. Reine Angew.
Math. 597 (2006), 175–236.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure TauCeti
open scoped Polynomial

universe u

namespace ValuationSubring

/-! ### Units and values -/

section Units

variable {N : Type*} [Field N] [IsAlgClosed N] (W : ValuationSubring N)

/-- For finitely many elements `f` of an algebraically closed valued field there is a unit `u` whose
residue is different from the residues of all elements `-f`. -/
theorem exists_valuation_add_eq_max {s : Set N} (hs : s.Finite) :
    ∃ u : N, W.valuation u = 1 ∧ ∀ f ∈ s, W.valuation (u + f) = max 1 (W.valuation f) := by
  have : IsAlgClosed (IsLocalRing.ResidueField W) :=
    TauCeti.ValuationRing.isAlgClosed_residueField W N
  -- a residue that is different from `0` and from all residues of the elements `-f`
  have hT : (insert 0 ((fun x : W => -IsLocalRing.residue W x) ''
      ((↑) ⁻¹' s : Set W))).Finite :=
    ((hs.preimage Subtype.val_injective.injOn).image _).insert 0
  obtain ⟨α, hα⟩ := hT.infinite_compl.nonempty
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective α
  have h1 (x : W) (hx : IsLocalRing.residue W x ≠ 0) : W.valuation (x : N) = 1 := by
    refine (W.valuation_eq_one_iff x).1 ?_
    by_contra h
    exact hx ((IsLocalRing.residue_eq_zero_iff x).2 h)
  refine ⟨u, h1 u fun h => hα (h ▸ Set.mem_insert _ _), fun f hf => ?_⟩
  have hu := h1 u fun h => hα (h ▸ Set.mem_insert _ _)
  rcases le_or_gt (W.valuation f) 1 with h | h
  · rw [max_eq_left h]
    let g : W := ⟨f, (W.valuation_le_one_iff f).1 h⟩
    refine h1 (u + g) fun h₀ => hα (Set.mem_insert_of_mem _ ⟨g, hf, ?_⟩)
    rw [map_add] at h₀
    exact (eq_neg_of_add_eq_zero_left h₀).symm
  · rw [max_eq_right h.le]
    rw [add_comm]
    exact W.valuation.map_add_eq_of_lt_left (hu.trans_lt h)

/-- The value group of an algebraically closed field with a nontrivial valuation is dense, and it
has no smallest positive element. -/
theorem exists_valuation_between (hW : W ≠ ⊤) {a b : N} (h : W.valuation a < W.valuation b) :
    ∃ c, W.valuation a < W.valuation c ∧ W.valuation c < W.valuation b := by
  have hb : W.valuation b ≠ 0 := (zero_le.trans_lt h).ne'
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨t, ht⟩ : ∃ t, t ∉ W := by
      by_contra! h'
      exact hW (_root_.eq_top_iff.2 fun x _ => h' x)
    have ht' : 1 < W.valuation t := not_le.1 fun h' => ht ((W.valuation_le_one_iff t).1 h')
    refine ⟨b / t, ?_, ?_⟩
    · rw [map_zero, map_div₀]
      exact div_pos (pos_iff_ne_zero.2 hb) (zero_lt_one.trans ht')
    · rw [map_div₀, div_eq_mul_inv]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hb) (inv_lt_one_of_one_lt₀ ht')
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a * b) two_pos
    have hc' : W.valuation c ^ 2 = W.valuation a * W.valuation b := by
      rw [← map_pow, hc, map_mul]
    have ha' : 0 < W.valuation a := pos_iff_ne_zero.2 ((map_ne_zero _).2 ha)
    refine ⟨c, lt_of_not_ge fun h' => ?_, lt_of_not_ge fun h' => ?_⟩
    · have h₁ : W.valuation c ^ 2 ≤ W.valuation a * W.valuation a := by
        rw [sq]; exact mul_le_mul' h' h'
      rw [hc'] at h₁
      exact (mul_lt_mul_of_pos_left h ha').not_ge h₁
    · have h₁ : W.valuation b * W.valuation b ≤ W.valuation c ^ 2 := by
        rw [sq]; exact mul_le_mul' h' h'
      rw [hc'] at h₁
      exact (mul_lt_mul_of_pos_right h (ha'.trans h)).not_ge h₁

omit [IsAlgClosed N] in
/-- A nontrivial valuation has arbitrarily large values. -/
theorem exists_lt_valuation (hW : W ≠ ⊤) (a : N) : ∃ c, W.valuation a < W.valuation c := by
  obtain ⟨t, ht⟩ : ∃ t, t ∉ W := by
    by_contra! h'
    exact hW (_root_.eq_top_iff.2 fun x _ => h' x)
  have ht' : 1 < W.valuation t := not_le.1 fun h' => ht ((W.valuation_le_one_iff t).1 h')
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨1, by simp⟩
  · refine ⟨a * t, ?_⟩
    rw [map_mul]
    exact lt_mul_of_one_lt_right (pos_iff_ne_zero.2 ((map_ne_zero _).2 ha)) ht'

end Units

/-! ### The main step -/

section Step

variable {E M N : Type*} [Field E] [IsAlgClosed E] [Field M] [Field N] [IsAlgClosed N]
  (V : ValuationSubring M) (W : ValuationSubring N) (ι : E →+* M) (ψ : E →+* N)

omit [IsAlgClosed E] in
/-- The comparison of two monomials in the value of `y` with the exponents `m` and `m + n + 1`. -/
private theorem monomial_le_iff {F : Type*} [Field F] (U : ValuationSubring F) (φ : E →+* F)
    {a a' g : E} (m n : ℕ) (ha' : a' ≠ 0) (hg : g ^ (n + 1) = a / a') {y : F} (hy : y ≠ 0) :
    (U.valuation (φ a) * U.valuation y ^ m ≤ U.valuation (φ a') * U.valuation y ^ (m + n + 1) ↔
      U.valuation (φ g) ≤ U.valuation y) ∧
    (U.valuation (φ a') * U.valuation y ^ (m + n + 1) ≤ U.valuation (φ a) * U.valuation y ^ m ↔
      U.valuation y ≤ U.valuation (φ g)) := by
  have hy' : 0 < U.valuation y ^ m := pow_pos (pos_iff_ne_zero.2 ((map_ne_zero _).2 hy)) m
  have h₁ : 0 < U.valuation (φ a') :=
    pos_iff_ne_zero.2 ((map_ne_zero _).2 ((map_ne_zero φ).2 ha'))
  have h₂ : U.valuation (φ a) = U.valuation (φ a') * U.valuation (φ g) ^ (n + 1) := by
    rw [← map_pow, ← map_pow, hg, ← map_mul, ← map_mul, mul_div_cancel₀ _ ha']
  have h₃ : U.valuation y ^ (m + n + 1) = U.valuation y ^ (n + 1) * U.valuation y ^ m := by
    rw [← pow_add]; congr 1; omega
  rw [h₂, h₃, mul_assoc, mul_le_mul_iff_right₀ h₁, mul_le_mul_iff_left₀ hy',
    mul_le_mul_iff_right₀ h₁, mul_le_mul_iff_left₀ hy']
  exact ⟨pow_le_pow_iff_left₀ zero_le zero_le n.succ_ne_zero,
    pow_le_pow_iff_left₀ zero_le zero_le n.succ_ne_zero⟩

/-- The value of a polynomial over an algebraically closed subfield in terms of its roots. -/
theorem valuation_eval₂_eq_prod {F : Type*} [Field F] (U : ValuationSubring F) (φ : E →+* F)
    (P : E[X]) (x : F) : U.valuation (P.eval₂ φ x) = U.valuation (φ P.leadingCoeff) *
      (P.roots.map fun r => U.valuation (x - φ r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, Polynomial.eval₂_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp [Function.comp_def]

/-- The value of `y` has the same position with respect to the value of `g` as the value of `c`. -/
def SamePosition (y : M) (c : N) (g : E) : Prop :=
  (V.valuation (ι g) ≤ V.valuation y ↔ W.valuation (ψ g) ≤ W.valuation c) ∧
    (V.valuation y ≤ V.valuation (ι g) ↔ W.valuation c ≤ W.valuation (ψ g))

variable {V W ι ψ}
variable (h : ∀ a b, V.valuation (ι a) ≤ V.valuation (ι b) ↔ W.valuation (ψ a) ≤ W.valuation (ψ b))

include h

omit [IsAlgClosed E] in
/-- For every element `y ≠ 0` of `M` there is an element of `N` whose value has the same position
with respect to finitely many values of elements of `E`. -/
theorem exists_samePosition (hW : W ≠ ⊤) {G : Set E} (hG : G.Finite) {y : M} (hy : y ≠ 0) :
    ∃ c : N, c ≠ 0 ∧ ∀ g ∈ G, SamePosition V W ι ψ y c g := by
  have hy' : 0 < V.valuation y := pos_iff_ne_zero.2 ((map_ne_zero _).2 hy)
  have hlt (a b : E) : V.valuation (ι a) < V.valuation (ι b) ↔
      W.valuation (ψ a) < W.valuation (ψ b) := by
    rw [← not_le, ← not_le, h]
  by_cases h₀ : ∃ g₀ ∈ G, V.valuation (ι g₀) = V.valuation y
  · obtain ⟨g₀, -, hg₀⟩ := h₀
    refine ⟨ψ g₀, ?_, fun g _ => ?_⟩
    · rintro h₁
      rw [map_eq_zero] at h₁
      rw [h₁, map_zero, map_zero] at hg₀
      exact hy'.ne hg₀
    · rw [SamePosition, ← hg₀]
      exact ⟨h _ _, h _ _⟩
  push Not at h₀
  -- the largest value below and the smallest value above the value of `y`
  obtain ⟨a, ⟨haG, hay⟩, ha⟩ := Set.exists_max_image {g | g ∈ insert 0 G ∧
    V.valuation (ι g) < V.valuation y} (fun g => V.valuation (ι g))
    ((hG.insert 0).subset fun g hg => hg.1) ⟨0, Set.mem_insert _ _, by simpa using hy'⟩
  have key (c : N) (h₁ : W.valuation (ψ a) < W.valuation c)
      (h₂ : ∀ g ∈ G, V.valuation y < V.valuation (ι g) → W.valuation c < W.valuation (ψ g)) :
      ∃ c : N, c ≠ 0 ∧ ∀ g ∈ G, SamePosition V W ι ψ y c g := by
    refine ⟨c, fun hc => ?_, fun g hg => ?_⟩
    · rw [hc, map_zero] at h₁
      exact not_lt_zero h₁
    · rcases lt_or_gt_of_ne (h₀ g hg) with h₃ | h₃
      · have h₄ : W.valuation (ψ g) < W.valuation c :=
          ((h _ _).1 (ha g ⟨Set.mem_insert_of_mem _ hg, h₃⟩)).trans_lt h₁
        exact ⟨iff_of_true h₃.le h₄.le, iff_of_false h₃.not_ge h₄.not_ge⟩
      · have h₄ := h₂ g hg h₃
        exact ⟨iff_of_false h₃.not_ge h₄.not_ge, iff_of_true h₃.le h₄.le⟩
  by_cases h₁ : ∃ g ∈ G, V.valuation y < V.valuation (ι g)
  · obtain ⟨b, ⟨hbG, hby⟩, hb⟩ := Set.exists_min_image {g | g ∈ G ∧
      V.valuation y < V.valuation (ι g)} (fun g => V.valuation (ι g))
      (hG.subset fun g hg => hg.1) h₁
    obtain ⟨c, hc, hc'⟩ := W.exists_valuation_between hW ((hlt a b).1 (hay.trans hby))
    exact key c hc fun g hg hg' => hc'.trans_le ((h _ _).1 (hb g ⟨hg, hg'⟩))
  · obtain ⟨c, hc⟩ := W.exists_lt_valuation hW (ψ a)
    exact key c hc fun g hg hg' => (h₁ ⟨g, hg, hg'⟩).elim

/-- For a comparison of two monomials in a value `γ` there is an element `g` of `E` such that only
the position of `γ` with respect to the value of `g` matters. -/
theorem exists_threshold (a a' : E) (m m' : ℕ) : ∃ g : E, ∀ (y : M) (c : N), y ≠ 0 → c ≠ 0 →
    SamePosition V W ι ψ y c g →
      (V.valuation (ι a) * V.valuation y ^ m ≤ V.valuation (ι a') * V.valuation y ^ m' ↔
        W.valuation (ψ a) * W.valuation c ^ m ≤ W.valuation (ψ a') * W.valuation c ^ m') := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, fun y c _ _ _ => by simp⟩
  rcases eq_or_ne a' 0 with rfl | ha'
  · refine ⟨0, fun y c hy hc _ => ?_⟩
    simp [ha, hy, hc]
  rcases lt_trichotomy m m' with hm | rfl | hm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
    obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (a / a') n.succ_pos
    exact ⟨g, fun y c hy hc hyc => ((monomial_le_iff V ι m n ha' hg hy).1.trans hyc.1).trans
      (monomial_le_iff W ψ m n ha' hg hc).1.symm⟩
  · refine ⟨0, fun y c hy hc _ => ?_⟩
    rw [mul_le_mul_iff_left₀ (pow_pos (pos_iff_ne_zero.2 ((map_ne_zero _).2 hy)) m),
      mul_le_mul_iff_left₀ (pow_pos (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)) m), h]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
    obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (a' / a) n.succ_pos
    exact ⟨g, fun y c hy hc hyc => ((monomial_le_iff V ι m' n ha hg hy).2.trans hyc.2).trans
      (monomial_le_iff W ψ m' n ha hg hc).2.symm⟩

omit h [IsAlgClosed N] in
/-- If the value of `b - r` is the maximum of the values of `y` and `r₀ - r` for all roots `r` of
`P`, then the value of `P b` is a monomial in the value of `y`, and this monomial depends only on
the position of the value of `y` with respect to the values of the elements `r₀ - r`. -/
theorem exists_valuation_eval₂_eq (P : E[X]) (r₀ : E) {b y : M}
    (hb : ∀ r ∈ P.roots, V.valuation (b - ι r) = max (V.valuation y) (V.valuation (ι (r₀ - r)))) :
    ∃ (a : E) (m : ℕ), V.valuation (P.eval₂ ι b) = V.valuation (ι a) * V.valuation y ^ m ∧
      ∀ b' c : N, (∀ r ∈ P.roots, SamePosition V W ι ψ y c (r₀ - r)) →
        (∀ r ∈ P.roots, W.valuation (b' - ψ r) =
          max (W.valuation c) (W.valuation (ψ (r₀ - r)))) →
        W.valuation (P.eval₂ ψ b') = W.valuation (ψ a) * W.valuation c ^ m := by
  have key (s : Multiset E) (hs : ∀ r ∈ s, V.valuation (b - ι r) =
      max (V.valuation y) (V.valuation (ι (r₀ - r)))) : ∃ (a : E) (m : ℕ),
      (s.map fun r => V.valuation (b - ι r)).prod = V.valuation (ι a) * V.valuation y ^ m ∧
      ∀ b' c : N, (∀ r ∈ s, SamePosition V W ι ψ y c (r₀ - r)) →
        (∀ r ∈ s, W.valuation (b' - ψ r) = max (W.valuation c) (W.valuation (ψ (r₀ - r)))) →
        (s.map fun r => W.valuation (b' - ψ r)).prod = W.valuation (ψ a) * W.valuation c ^ m := by
    induction s using Multiset.induction with
    | empty => exact ⟨1, 0, by simp, fun b' c _ _ => by simp⟩
    | cons r s ih =>
      obtain ⟨a, m, h₁, h₂⟩ := ih fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
      rcases le_total (V.valuation (ι (r₀ - r))) (V.valuation y) with hr | hr
      · refine ⟨a, m + 1, ?_, fun b' c hc hb' => ?_⟩
        · rw [Multiset.map_cons, Multiset.prod_cons, hs r (Multiset.mem_cons_self _ _),
            max_eq_left hr, h₁, pow_succ', mul_left_comm]
        · rw [Multiset.map_cons, Multiset.prod_cons, hb' r (Multiset.mem_cons_self _ _),
            max_eq_left ((hc r (Multiset.mem_cons_self _ _)).1.1 hr),
            h₂ b' c (fun r' hr' => hc r' (Multiset.mem_cons_of_mem hr'))
              (fun r' hr' => hb' r' (Multiset.mem_cons_of_mem hr')), pow_succ', mul_left_comm]
      · refine ⟨(r₀ - r) * a, m, ?_, fun b' c hc hb' => ?_⟩
        · rw [Multiset.map_cons, Multiset.prod_cons, hs r (Multiset.mem_cons_self _ _),
            max_eq_right hr, h₁, map_mul, map_mul, mul_assoc]
        · rw [Multiset.map_cons, Multiset.prod_cons, hb' r (Multiset.mem_cons_self _ _),
            max_eq_right ((hc r (Multiset.mem_cons_self _ _)).2.1 hr),
            h₂ b' c (fun r' hr' => hc r' (Multiset.mem_cons_of_mem hr'))
              (fun r' hr' => hb' r' (Multiset.mem_cons_of_mem hr')), map_mul, map_mul, mul_assoc]
  obtain ⟨a, m, h₁, h₂⟩ := key P.roots hb
  refine ⟨P.leadingCoeff * a, m, ?_, fun b' c hc hb' => ?_⟩
  · rw [valuation_eval₂_eq_prod, h₁, map_mul, map_mul, mul_assoc]
  · rw [valuation_eval₂_eq_prod, h₂ b' c hc hb', map_mul, map_mul, mul_assoc]

/-- **The main step of quantifier elimination.** Let `E` be an algebraically closed field with
embeddings `ι` and `ψ` in two valued fields `M` and `N` that induce the same valuation on `E`, where
`N` is algebraically closed and its valuation is not trivial. For finitely many pairs `(P k, Q k)`
of polynomials over `E` and every element `b` of `M` there is an element `c` of `N` such that
`v (P k (b)) ≤ v (Q k (b))` if and only if `v (P k (c)) ≤ v (Q k (c))`, for all `k`. -/
theorem exists_forall_eval₂_iff (hW : W ≠ ⊤) {κ : Type*} [Finite κ] (P Q : κ → E[X]) (b : M) :
    ∃ c : N, ∀ k, V.valuation ((P k).eval₂ ι b) ≤ V.valuation ((Q k).eval₂ ι b) ↔
      W.valuation ((P k).eval₂ ψ c) ≤ W.valuation ((Q k).eval₂ ψ c) := by
  classical
  -- the roots of the polynomials
  let R : Set E := insert 0 (⋃ k, {r | r ∈ (P k).roots ∨ r ∈ (Q k).roots})
  have hR : R.Finite := by
    refine Set.Finite.insert 0 (Set.finite_iUnion fun k => ?_)
    exact ((P k).roots.toFinset ∪ (Q k).roots.toFinset).finite_toSet.subset fun r hr => by
      simpa using hr
  have hPR (k : κ) (r : E) (hr : r ∈ (P k).roots) : r ∈ R :=
    Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨k, .inl hr⟩)
  have hQR (k : κ) (r : E) (hr : r ∈ (Q k).roots) : r ∈ R :=
    Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨k, .inr hr⟩)
  -- the root `r₀` that is closest to `b`
  obtain ⟨r₀, hr₀, hmin⟩ := Set.exists_min_image R (fun r => V.valuation (b - ι r)) hR
    ⟨0, Set.mem_insert _ _⟩
  rcases eq_or_ne (b - ι r₀) 0 with hb₀ | hb₀
  · obtain rfl := sub_eq_zero.1 hb₀
    refine ⟨ψ r₀, fun k => ?_⟩
    rw [Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply,
      Polynomial.eval₂_at_apply, h]
  have hbr (r : E) (hr : r ∈ R) : V.valuation (b - ι r) =
      max (V.valuation (b - ι r₀)) (V.valuation (ι (r₀ - r))) := by
    have h₁ : b - ι r = (b - ι r₀) + ι (r₀ - r) := by rw [map_sub]; ring
    rcases eq_or_ne (V.valuation (b - ι r₀)) (V.valuation (ι (r₀ - r))) with h₂ | h₂
    · refine le_antisymm (h₁ ▸ V.valuation.map_add _ _) ?_
      rw [← h₂, max_self]
      exact hmin r hr
    · rw [h₁, V.valuation.map_add_of_distinct_val h₂]
  -- the values as monomials, and the thresholds for their comparison
  choose a m ham ham' using fun k => exists_valuation_eval₂_eq (W := W) (ψ := ψ) (P k) r₀
    fun r hr => hbr r (hPR k r hr)
  choose a' m' ham₁ ham₁' using fun k => exists_valuation_eval₂_eq (W := W) (ψ := ψ) (Q k) r₀
    fun r hr => hbr r (hQR k r hr)
  choose g hg using fun k => exists_threshold h (a k) (a' k) (m k) (m' k)
  obtain ⟨c, hc₀, hc⟩ := exists_samePosition h hW
    ((hR.image fun r => r₀ - r).union (Set.finite_range g)) hb₀
  -- a point at the distance `v c` from `r₀` that is as far as possible from the other roots
  obtain ⟨w, hw, hw'⟩ := W.exists_valuation_add_eq_max (hR.image fun r => ψ (r₀ - r) / c)
  have hc' : W.valuation c ≠ 0 := (map_ne_zero _).2 hc₀
  have hcr (r : E) (hr : r ∈ R) : W.valuation (ψ r₀ + c * w - ψ r) =
      max (W.valuation c) (W.valuation (ψ (r₀ - r))) := by
    have h₁ : ψ r₀ + c * w - ψ r = c * (w + ψ (r₀ - r) / c) := by
      rw [mul_add, mul_div_cancel₀ _ hc₀, map_sub]; ring
    rw [h₁, map_mul, hw' _ ⟨r, hr, rfl⟩, map_div₀,
      (mul_right_mono (a := W.valuation c)).map_max, mul_one, mul_div_cancel₀ _ hc']
  refine ⟨ψ r₀ + c * w, fun k => ?_⟩
  have hpos (r : E) (hr : r ∈ R) : SamePosition V W ι ψ (b - ι r₀) c (r₀ - r) :=
    hc _ (.inl ⟨r, hr, rfl⟩)
  rw [ham k, ham₁ k, ham' k _ c (fun r hr => hpos r (hPR k r hr)) fun r hr => hcr r (hPR k r hr),
    ham₁' k _ c (fun r hr => hpos r (hQR k r hr)) fun r hr => hcr r (hQR k r hr)]
  exact hg k _ _ hb₀ hc₀ (hc _ (.inr ⟨k, rfl⟩))

end Step

end ValuationSubring

/-! ### The theory -/

namespace FirstOrder.Language

/-- The theory of algebraically closed fields with a nontrivial valuation. -/
noncomputable def Theory.acvf : valLang.Theory :=
  (Theory.valuedField ∪ (LHom.sumInl : Language.ring →ᴸ valLang).onTheory
    (FirstOrder.Field.genericMonicPolyHasRoot '' {n | 0 < n})) ∪
    {∃' ∼(valDvd.boundedFormula₂ (Term.func (.inl Ring.oneFunc) ![]) (&0))}

/-- The last axiom says that some element does not belong to the valuation ring. -/
private theorem realize_nontrivial_iff {K : Type*} [Field K] (V : ValuationSubring K) :
    (letI := V.valStructure; K ⊨ (∃' ∼(valDvd.boundedFormula₂
      (Term.func (.inl Ring.oneFunc) ![]) (&0)) : valLang.Sentence)) ↔ V ≠ ⊤ := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have h₁ : (∃ t, t ∉ V) ↔ V ≠ ⊤ := by
    rw [Ne, _root_.eq_top_iff, not_le_iff_exists_mem_notMem]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, trivial, ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
  rw [← h₁]
  refine BoundedFormula.realize_ex.trans (exists_congr fun t => not_congr ?_)
  refine BoundedFormula.realize_rel₂.trans ?_
  refine Iff.trans (iff_of_eq ?_) (V.valStructure_relMap_valDvd_one_iff t)
  refine congrArg _ (funext fun i => ?_)
  fin_cases i
  · exact (congrFun (V.valStructure_funMap Ring.oneFunc) _).trans (Ring.CompatibleRing.funMap_one _)
  · rfl

/-- Every algebraically closed field with a nontrivial valuation is a model of the theory. -/
theorem model_acvf {K : Type*} [Field K] [IsAlgClosed K] (V : ValuationSubring K) (hV : V ≠ ⊤) :
    letI := V.valStructure; K ⊨ Theory.acvf := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  refine Theory.model_union_iff.2 ⟨Theory.model_union_iff.2 ⟨V.model_valuedField, ?_⟩, ?_⟩
  · refine (LHom.onTheory_model _ _).2 ?_
    simp only [Theory.model_iff, Set.mem_image, forall_exists_index, and_imp]
    rintro _ n hn rfl
    rw [FirstOrder.Field.realize_genericMonicPolyHasRoot]
    rintro ⟨p, _, rfl⟩
    exact IsAlgClosed.exists_root p (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.1 hn))
  · exact Theory.model_singleton_iff.2 ((realize_nontrivial_iff V).2 hV)

/-- Every model of the theory is an algebraically closed field with the structure that is given by
a nontrivial valuation. -/
theorem exists_valStructure_eq_of_model_acvf (M : Type*) [S : valLang.Structure M]
    [hM : M ⊨ Theory.acvf] : ∃ (_ : Field M) (_ : IsAlgClosed M) (V : ValuationSubring M),
      V ≠ ⊤ ∧ V.valStructure = S := by
  have h₁ := (Theory.model_union_iff.1 hM).1
  have : M ⊨ Theory.valuedField := (Theory.model_union_iff.1 h₁).1
  obtain ⟨_, V, rfl⟩ := exists_valStructure_eq M
  let := Ring.compatibleRingOfRing M
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  refine ⟨inferInstance, ?_, V, ?_, rfl⟩
  · refine IsAlgClosed.of_exists_root _ fun p hpm hpi => ?_
    have h := (LHom.onTheory_model _ _).1 (Theory.model_union_iff.1 h₁).2
    simp only [Theory.model_iff, Set.mem_image, forall_exists_index, and_imp] at h
    have h₂ := h _ p.natDegree (Polynomial.natDegree_pos_iff_degree_pos.2
      (Polynomial.degree_pos_of_irreducible hpi)) rfl
    rw [FirstOrder.Field.realize_genericMonicPolyHasRoot] at h₂
    exact h₂ ⟨_, hpm, rfl⟩
  · exact (realize_nontrivial_iff V).1
      (Theory.model_singleton_iff.1 (Theory.model_union_iff.1 hM).2)

/-- **Quantifier elimination** for the theory of algebraically closed fields with a nontrivial
valuation. -/
theorem Theory.hasQuantifierElimination_acvf :
    Theory.HasQuantifierElimination.{u} Theory.acvf := by
  refine Theory.hasQuantifierElimination_of_exists_realize_of_embeddings ?_
  intro α _ φ hφ M N A SM SN SA hM hN _ _ f g a ⟨b, hb⟩
  obtain ⟨_, _, V, -, rfl⟩ := exists_valStructure_eq_of_model_acvf M
  obtain ⟨_, _, W, hW, rfl⟩ := exists_valStructure_eq_of_model_acvf N
  let := V.valStructure
  let := W.valStructure
  -- the values of polynomials with integer coefficients at the tuple `a`
  let f' : MvPolynomial α ℤ →+* M := (MvPolynomial.aeval (f ∘ a)).toRingHom
  let g' : MvPolynomial α ℤ →+* N := (MvPolynomial.aeval (g ∘ a)).toRingHom
  have hfg (P Q : MvPolynomial α ℤ) : V.valuation (f' P) ≤ V.valuation (f' Q) ↔
      W.valuation (g' P) ≤ W.valuation (g' Q) := by
    obtain ⟨θ, hθ, h⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le P Q
    exact ((h M V (f ∘ a)).symm.trans (hθ.realize_formula_embedding f)).trans
      ((hθ.realize_formula_embedding g).symm.trans (h N W (g ∘ a)))
  -- the algebraic closure `E` in `M` of the field that the tuple generates
  let K₀ : Subfield M := Subfield.closure (Set.range f')
  have hfK (P : MvPolynomial α ℤ) : f' P ∈ K₀ := Subfield.subset_closure ⟨P, rfl⟩
  let E := algebraicClosure K₀ M
  have hE : IsAlgClosure K₀ E := inferInstance
  have : IsAlgClosed E := hE.isAlgClosed
  let f'' : MvPolynomial α ℤ →+* E := (algebraMap K₀ E).comp (f'.codRestrict K₀ hfK)
  have hf'' (P : MvPolynomial α ℤ) : algebraMap E M (f'' P) = f' P := rfl
  let K₁ : Subfield E := (algebraMap K₀ E).fieldRange
  have : Algebra.IsAlgebraic K₁ E := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hE.isAlgebraic.isAlgebraic x
    refine ⟨p.map (algebraMap K₀ E).rangeRestrictField, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E).rangeRestrictField.injective).2 hp
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
  obtain ⟨ψ, hψ, hψV⟩ := ValuationSubring.exists_ringHom_comap_eq
    (V.comap (algebraMap E M)) W f'' g' (fun P Q => by
      rw [ValuationSubring.valuation_comap_le_iff, hf'', hf'', hfg]) K₁ (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 x.2
      rw [← RingHom.coe_range, Subring.closure_eq] at hy hz
      obtain ⟨P, rfl⟩ := hy
      obtain ⟨Q, rfl⟩ := hz
      refine ⟨P, Q, (algebraMap E M).injective ?_⟩
      rw [map_div₀, hf'', hf'']
      exact hyz.symm)
  have hVW (x y : E) : V.valuation (algebraMap E M x) ≤ V.valuation (algebraMap E M y) ↔
      W.valuation (ψ x) ≤ W.valuation (ψ y) := by
    rw [← ValuationSubring.valuation_comap_le_iff, ← hψV, ValuationSubring.valuation_comap_le_iff]
  -- the formula as a combination of comparisons of values of polynomials in one variable
  obtain ⟨m, P, Q, θ, hθ⟩ := hφ.exists_realize_iff_valuation_le
  let F (R : MvPolynomial (α ⊕ Fin 1) ℤ) : E[X] := MvPolynomial.eval₂ (Int.castRingHom E[X])
    (Sum.elim (fun i => Polynomial.C (f'' (MvPolynomial.X i))) fun _ => Polynomial.X) R
  have hF {L : Type} [Field L] (χ : E →+* L) (e : α → L)
      (he : ∀ i, χ (f'' (MvPolynomial.X i)) = e i) (x : L) (R : MvPolynomial (α ⊕ Fin 1) ℤ) :
      (F R).eval₂ χ x =
        MvPolynomial.aeval (Sum.elim e (Fin.snoc (default : Fin 0 → L) x)) R := by
    have h : ((Polynomial.eval₂RingHom χ x).comp (MvPolynomial.eval₂Hom (Int.castRingHom E[X])
        (Sum.elim (fun i => Polynomial.C (f'' (MvPolynomial.X i))) fun _ => Polynomial.X))) =
        (MvPolynomial.aeval (Sum.elim e (Fin.snoc (default : Fin 0 → L) x))).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) ?_
      rintro (i | i)
      · simp [he]
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simp [Fin.snoc]
    exact congrArg (fun κ => κ R) h
  obtain ⟨c, hc⟩ := ValuationSubring.exists_forall_eval₂_iff hVW hW (fun k => F (P k))
    (fun k => F (Q k)) b
  refine ⟨c, ?_⟩
  have h₁ := (hθ M V _).1 hb
  refine (hθ N W _).2 ((iff_of_eq (congrArg θ (Set.ext fun k => ?_))).mp h₁)
  have h₂ := hc k
  rw [hF _ (f ∘ a) (fun i => by rw [hf'']; simp [f']),
    hF _ (f ∘ a) (fun i => by rw [hf'']; simp [f']),
    hF ψ (g ∘ a) (fun i => by rw [hψ]; simp [g']),
    hF ψ (g ∘ a) (fun i => by rw [hψ]; simp [g'])] at h₂
  exact h₂

end FirstOrder.Language

/-- **Quantifier elimination for algebraically closed valued fields.** Every formula of the language
of valued fields is equivalent to a quantifier-free formula in all algebraically closed fields with
a nontrivial valuation. -/
theorem ValuationSubring.exists_isQF_realize_iff {α : Type} (φ : valLang.Formula α) :
    ∃ ψ : valLang.Formula α, ψ.IsQF ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (V : ValuationSubring K), V ≠ ⊤ → ∀ x : α → K, V.Realize φ x ↔ V.Realize ψ x := by
  obtain ⟨ψ, hψ, h⟩ :=
    (Theory.hasQuantifierElimination_acvf.isQFEquivalent φ).exists_representative
  refine ⟨ψ, hψ, fun K _ _ V hV x => ?_⟩
  let := V.valStructure
  have := model_acvf V hV
  exact h.realize_iff
