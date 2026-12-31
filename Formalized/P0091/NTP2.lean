module

public import Formalized.P0091.Glue
public import Formalized.P0091.Patterns
public import Formalized.P0091.Signs

/-!
# The theory is NTP₂

Suppose that a formula `φ(x; y)` has the tree property of the second kind. We take an array `c i j`
of tuples and a solution `a` of the first formulas `φ(x; c i 0)` of all rows, such that all rows
have the same type over `a` (`Formalized.P0091.Patterns`). By the counting argument in
`Formalized.P0091.Signs`, the probabilities for `(a, c 0 j)` do not depend on `j`. So the labels of
`(a, c 0 0)` are rounded values of the probabilities for `(a, c 0 j)`, and by the gluing lemma there
is a tuple `a'` such that `(a', c 0 j)` has these labels for all `j`. So all formulas `φ(x; c 0 j)`
of the row `0` have a common solution. This contradicts the tree property of the second kind.

* `P0091.isNTP2_theory`: the theory is NTP₂.
-/

@[expose] public section

namespace P0091

open FirstOrder Language Function Rounded

/-- **The theory is NTP₂.** -/
theorem isNTP2_theory : theory.IsNTP2 := by
  intro m n φ h
  obtain ⟨N, _, _, _, a, c, k, hpath, hpair, hrow, hφ, hinc⟩ := h.exists_rows card_lang_le
  obtain ⟨F, hF⟩ := exists_frame_of_model N
  obtain ⟨ψ, hψ, hφψ⟩ := exists_isQF_realize_iff.{0} φ
  let ev (j : ℕ) : List ℕ × (Fin m ⊕ Fin n) → N := F.at (Sum.elim a (c 0 j))
  -- the probabilities for `(a, c 0 j)` do not depend on `j`
  have key (j : ℕ) {l : ℕ} (e : Fin (l + 2) → List ℕ × (Fin m ⊕ Fin n)) :
      F.ord.p (ev j ∘ e) = F.ord.p (ev 0 ∘ e) := by
    let w (i : ℕ) (s : Bool) : List ℕ × Fin n → N := F.at (c i (if s then j else 0))
    have hw (s : Bool) : Sum.elim (F.at a) (w 0 s) ∘ Equiv.prodSumDistrib _ _ _ ∘ e =
        ev (if s then j else 0) ∘ e := by
      funext x
      rcases h : e x with ⟨u, y | y⟩ <;> simp [h, ev, w, Labelling.at]
    have := F.ord.p_eq_of_signs (F.at a) w (fun σ τ l e => ?_) (fun i s l e => ?_)
      (Equiv.prodSumDistrib _ _ _ ∘ e)
    · rwa [hw, hw] at this
    · exact p_eq_of_sameType hF hF
        (hpath (fun i => if σ i then j else 0) fun i => if τ i then j else 0)
        fun x => ((e x).2.1, (e x).1, (e x).2.2)
    · have := p_eq_of_sameType hF hF (hrow i) fun x => (e x).elim (fun q => (q.1, Sum.inl q.2))
        fun q => (q.1, Sum.inr (if s then j else 0, q.2))
      convert this using 2 <;>
      · funext x
        simp only [comp_apply]
        rcases e x with q | q <;> rfl
  have h₁ (j : ℕ) (p q : List ℕ × (Fin m ⊕ Fin n)) : ev j p = ev j q ↔ ev 0 p = ev 0 q := by
    rw [F.ord.eq_iff_p_pair, F.ord.eq_iff_p_pair, ← comp_pair, ← comp_pair, ← comp_pair,
      ← comp_pair, key j ![p, q], key j ![q, p] ]
  have h₂ (i j : ℕ) (p q : List ℕ × (Fin m ⊕ Fin n)) (h : ev i p = ev j q) : ev 0 p = ev 0 q := by
    -- two different members of the row `0`
    have lt {i j : ℕ} (hij : i < j) {p q : List ℕ × Fin n} (h : F.at (c 0 i) p = F.at (c 0 j) q) :
        F.at (c 0 0) p = F.at (c 0 0) q := by
      have h' {i' j' : ℕ} (hij' : i' < j') : F.at (c 0 i') p = F.at (c 0 j') q :=
        (at_eq_iff_of_sameType hF hF ((hpair i j hij).trans (hpair i' j' hij').symm)
          (p.1, .inl p.2) (q.1, .inr q.2)).1 h
      have h₃ : ev 1 (p.1, .inr p.2) = ev 1 (q.1, .inr q.2) :=
        (h' (show 1 < 2 by norm_num)).trans
          ((h' (show 0 < 2 by norm_num)).symm.trans (h' (show 0 < 1 by norm_num)))
      exact (h₁ 1 _ _).1 h₃
    obtain ⟨u, x | x⟩ := p <;> obtain ⟨u', y | y⟩ := q
    · exact h
    · exact (h₁ j _ _).1 h
    · exact (h₁ i _ _).1 h
    · rcases lt_trichotomy i j with hij | rfl | hij
      · exact lt hij (p := (u, x)) (q := (u', y)) h
      · exact (h₁ i _ _).1 h
      · exact (lt hij (p := (u', y)) (q := (u, x)) h.symm).symm
  have hrow₀ (j : ℕ) : lang.SameType (c 0 0) (c 0 j) :=
    (hpath (fun _ => 0) fun _ => j).comp fun y => (0, y)
  -- the labels of `(a, c 0 0)` are rounded values of the probabilities for `(a, c 0 j)`
  have herr (j k : ℕ) {l : ℕ} (e : Fin (l + 2) → List ℕ × (Fin m ⊕ Fin n))
      (hA : ¬ ∀ i, ∃ j' q, ev j (e i) = F.at (c 0 j') q) (hB : ¬ ∀ i, ∃ q, ev j (e i) = F.at a q) :
      |F.ord.p (ev j ∘ e) - val (F.lab k (ev 0 ∘ e))| ≤ rad k := by
    rw [key]
    rcases F.err k (ev 0 ∘ e) with h | ⟨v, r, hs, -⟩
    · exact h
    rcases hs.entries_mem with h | h
    · refine (hB fun i => ?_).elim
      obtain ⟨q, hq⟩ := h i
      exact ⟨q, (h₁ j _ (q.1, .inl q.2)).2 hq⟩
    · refine (hA fun i => ?_).elim
      obtain ⟨q, hq⟩ := h i
      exact ⟨j, q, (h₁ j _ (q.1, .inr q.2)).2 hq⟩
  -- a common solution `b` of all formulas of the row `0`
  obtain ⟨N', _, _, _, b, c', hsame, hb⟩ := exists_glue hF a (c 0) 0 h₁ h₂ F.ord (fun _ => rfl)
    (fun _ => rfl) (fun _ => F.lab) (fun _ k _ x hx => F.lab_eq_zero k x hx)
    (fun j k _ e => lab_eq_of_sameType hF hF (hrow₀ j) k e) (fun _ _ _ _ => rfl)
    (fun i j k _ e e' h => congrArg _ (funext fun x => h₂ i j _ _ (congrFun h x))) herr
  have hφ' (j : ℕ) : φ.Realize (Sum.elim b (c' j)) := by
    rw [hφψ, hb ψ hψ j, ← hF.eq_toStructure, ← hφψ]
    exact hφ
  -- so there is a solution in `N`, too
  classical
  obtain ⟨y, hy⟩ := hsame.symm.exists_forall_realize_sumElim (α := Fin m) (x := b)
    ((Finset.range k).image fun j => φ.relabel (Sum.elim .inr fun y => .inl (j, y))) (by
      intro θ hθ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hθ
      rw [Formula.realize_relabel]
      convert hφ' j using 1
      funext x
      cases x <;> rfl)
  refine hinc ⟨y, fun j hj => ?_⟩
  have := hy _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj))
  rw [Formula.realize_relabel] at this
  convert this using 1
  funext x
  cases x <;> rfl

end P0091
