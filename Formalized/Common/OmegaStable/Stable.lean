module

public import Formalized.Common.OmegaStable
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Formalized.Common.Monster.Saturated
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.OmegaStable.Supersimple
import Mathlib.Analysis.Real.Cardinality

/-!
# ω-stable theories are stable

`FirstOrder.Language.Theory.IsOmegaStable.isStable`: no formula has the order property in an
ω-stable theory.

This is the usual proof. Suppose that `φ(x; y)` has the order property. In a monster model there are
tuples `a_q` and `b_q` for the rational numbers `q`, such that `φ(a_p; b_q)` holds if and only if
`p < q`. By saturation there is for every real number `r` a tuple `c_r` such that `φ(c_r; b_q)`
holds if and only if `r < q`. The types of these tuples over the countable set of the entries of all
`b_q` are different. So there are uncountably many types over a countable set.
-/

@[expose] public section

universe u v

open Cardinal Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- **ω-stable theories are stable.** -/
theorem IsOmegaStable.isStable (hT : T.IsOmegaStable) : T.IsStable := by
  rintro m n φ ⟨M, _, _, _, a, b, hab⟩
  obtain ⟨𝕄, _, f, κ, _, _, -, -⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M ∅ (Fin 0)
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  have hκ : ℵ₀ < κ := RegularUncountable.aleph0_lt
  have hsat : L.IsSaturated κ 𝕄 := BigMonster.isSaturated
  -- a sequence of pairs that is indexed by the rational numbers
  let d : ℕ → (Fin m ⊕ Fin n) → 𝕄 := fun i => f ∘ Sum.elim (a i) (b i)
  have hd (i j : ℕ) : φ.Realize (Sum.elim (d i ∘ Sum.inl) (d j ∘ Sum.inr)) ↔ i < j := by
    rw [← hab, ← f.map_formula, Sum.comp_elim]
    rfl
  obtain ⟨e, -, -, he⟩ := hsat.exists_isIndiscernibleSeq hκ.le (A := ∅)
    (by simpa using aleph0_pos.trans hκ) (lift_mk_lt_of_finite hκ.le) d (I := ℚ)
    (lift_mk_lt_of_countable hκ)
  have key (k : ℕ) (ψ : L.Formula (Fin k × (Fin m ⊕ Fin n)))
      (h : ∀ i : Fin k → ℕ, StrictMono i → ψ.Realize fun x => d (i x.1) x.2) (i : Fin k → ℚ)
      (hi : StrictMono i) : ψ.Realize fun x => e (i x.1) x.2 := by
    have := he k ((L.lhomWithConstants (∅ : Set 𝕄)).onFormula ψ)
      (fun i hi => (LHom.realize_onFormula _ _).2 (h i hi)) i hi
    exact (LHom.realize_onFormula _ _).1 this
  have hpq (p q : ℚ) : φ.Realize (Sum.elim (e p ∘ Sum.inl) (e q ∘ Sum.inr)) ↔ p < q := by
    have hmono {x y : ℚ} (h : x < y) : StrictMono ![x, y] := by
      simpa [Fin.strictMono_iff_lt_succ] using h
    rcases lt_trichotomy p q with h | rfl | h
    · refine iff_of_true ?_ h
      have := key 2 (φ.relabel (Sum.elim (fun x => (0, .inl x)) fun y => (1, .inr y)))
        (fun i hi => by
          rw [Formula.realize_relabel]
          refine (iff_of_eq (congrArg φ.Realize ?_)).1 ((hd (i 0) (i 1)).2 (hi (by decide)))
          ext (x | y) <;> rfl) ![p, q] (hmono h)
      rw [Formula.realize_relabel] at this
      refine (iff_of_eq (congrArg φ.Realize ?_)).1 this
      ext (x | y) <;> rfl
    · refine iff_of_false ?_ (lt_irrefl p)
      have := key 1 (φ.relabel (Sum.elim (fun x => (0, .inl x)) fun y => (0, .inr y))).not
        (fun i _ => by
          rw [Formula.realize_not, Formula.realize_relabel]
          refine (iff_of_eq (congrArg (fun x => ¬ φ.Realize x) ?_)).1
            ((hd (i 0) (i 0)).not.2 (lt_irrefl _))
          ext (x | y) <;> rfl) ![p] (Subsingleton.strictMono _)
      rw [Formula.realize_not, Formula.realize_relabel] at this
      refine (iff_of_eq (congrArg (fun x => ¬ φ.Realize x) ?_)).1 this
      ext (x | y) <;> rfl
    · refine iff_of_false ?_ h.not_gt
      have := key 2 (φ.relabel (Sum.elim (fun x => (1, .inl x)) fun y => (0, .inr y))).not
        (fun i hi => by
          rw [Formula.realize_not, Formula.realize_relabel]
          refine (iff_of_eq (congrArg (fun x => ¬ φ.Realize x) ?_)).1
            ((hd (i 1) (i 0)).not.2 (hi (show (0 : Fin 2) < 1 by decide)).not_gt)
          ext (x | y) <;> rfl) ![q, p] (hmono h)
      rw [Formula.realize_not, Formula.realize_relabel] at this
      refine (iff_of_eq (congrArg (fun x => ¬ φ.Realize x) ?_)).1 this
      ext (x | y) <;> rfl
  -- for every real number a tuple that defines its cut
  have hc (r : ℝ) : ∃ c : Fin m → 𝕄, ∀ q : ℚ,
      φ.Realize (Sum.elim c (e q ∘ Sum.inr)) ↔ r < q := by
    classical
    let χ (q : ℚ) : L.Formula ((ℚ × Fin n) ⊕ Fin m) :=
      let θ := φ.relabel (Sum.elim Sum.inr fun y => Sum.inl (q, y))
      if r < q then θ else θ.not
    have hχ (q : ℚ) (c : Fin m → 𝕄) : (χ q).Realize (Sum.elim (fun p => e p.1 (.inr p.2)) c) ↔
        (φ.Realize (Sum.elim c (e q ∘ Sum.inr)) ↔ r < q) := by
      have h : (φ.relabel (Sum.elim Sum.inr fun y => Sum.inl (q, y))).Realize
          (Sum.elim (fun p : ℚ × Fin n => e p.1 (.inr p.2)) c) ↔
          φ.Realize (Sum.elim c (e q ∘ Sum.inr)) := by
        rw [Formula.realize_relabel]
        refine iff_of_eq (congrArg φ.Realize ?_)
        ext (x | y) <;> rfl
      by_cases hq : r < q
      · simp only [χ, hq, ↓reduceIte, h, iff_true]
      · simp only [χ, hq, ↓reduceIte, Formula.realize_not, h, iff_false]
    obtain ⟨c, hc⟩ := hsat.exists_realize_of_small hκ.le (ι := ℚ × Fin n) (J := Fin m)
      (lift_mk_lt_of_countable hκ) (lift_mk_lt_of_finite hκ.le) (fun p => e p.1 (.inr p.2))
      (range χ) fun s hs => by
        -- finitely many conditions: take the greatest number below `r` that occurs
        obtain ⟨t, rfl⟩ : ∃ t : Finset ℚ, t.image χ = s := by
          obtain ⟨t, -, ht⟩ := Finset.subset_set_image_iff.1 (hs.trans_eq image_univ.symm)
          exact ⟨t, ht⟩
        obtain ⟨p₀, hp₀⟩ := exists_rat_lt r
        obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
          (insert p₀ (t.filter fun q : ℚ => (q : ℝ) ≤ r)) id ⟨p₀, Finset.mem_insert_self _ _⟩
        have hpr : (p : ℝ) ≤ r := by
          rcases Finset.mem_insert.1 hp with rfl | hp
          · exact hp₀.le
          · exact (Finset.mem_filter.1 hp).2
        refine ⟨e p ∘ Sum.inl, fun ψ hψ => ?_⟩
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hψ
        rw [hχ, hpq]
        constructor
        · intro hlt
          by_contra hqr
          exact (hmax q (Finset.mem_insert_of_mem (Finset.mem_filter.2
            ⟨hq, not_lt.1 hqr⟩))).not_gt hlt
        · intro hlt
          exact_mod_cast hpr.trans_lt hlt
    exact ⟨c, fun q => (hχ q c).1 (hc _ ⟨q, rfl⟩)⟩
  choose c hc using hc
  -- these tuples have different types over a countable set
  let B : Set 𝕄 := range fun p : ℚ × Fin n => e p.1 (.inr p.2)
  obtain ⟨g, hg⟩ := hT.exists_seq (countable_range _ : B.Countable) m
  choose i hi using fun r => hg (c r)
  have hinj : Function.Injective i := by
    have h (r r' : ℝ) (hr : i r = i r') : ¬ r < r' := fun hlt => by
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
      have h₁ := ((hi r).trans (hr ▸ (hi r').symm)).realize_iff φ (e q ∘ Sum.inr)
        fun y => ⟨(q, y), rfl⟩
      rw [hc, hc] at h₁
      exact (h₁.1 hq).not_gt hq'
    exact fun r r' hr => le_antisymm (not_lt.1 (h r' r hr.symm)) (not_lt.1 (h r r' hr))
  exact not_countable hinj.countable

end FirstOrder.Language.Theory
