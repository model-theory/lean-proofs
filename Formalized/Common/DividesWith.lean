module

public import Formalized.Common.NSOP1.Limit
import Formalized.Common.NTP2

/-!
# Dividing with a fixed number

We work in a monster model `𝕄` of an arbitrary theory.

* `FirstOrder.Language.Formula.DividesWith`: the formula `φ(x; b)` `k`-divides over the set `C`. It
  divides over the small set `C` if and only if it `k`-divides over `C` for some number `k`.
* `FirstOrder.Language.Formula.dividesWith_of_forall_finite`: a formula that `k`-divides over every
  finite subset of a small set `C` also `k`-divides over `C`.
* `FirstOrder.Language.Formula.DividesWith.of_realizesLimit`: if a formula `k`-divides for almost
  all tuples of a family, then it also `k`-divides for the limits of the family.
* `FirstOrder.Language.mk_formula_prod_nat_le`: the number of formulas.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-- The formula `φ(x; b)` **`k`-divides** over the set `C`: there is a sequence of tuples `cᵢ` that
are conjugate to `b` over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. In a
monster model and for a small set `C`, *conjugate* means that the tuples have the same type over
`C`. -/
def Formula.DividesWith {α : Type u₁} {β : Type u₂} (φ : L.Formula (α ⊕ β)) (k : ℕ) (b : β → 𝕄)
    (C : Set 𝕄) : Prop :=
  ∃ c : ℕ → β → 𝕄, (∀ i, L.ConjOver C b (c i)) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → 𝕄, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

variable {n m k : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b b' : Fin m → 𝕄} {A C C' : Set 𝕄}

namespace Formula.DividesWith

/-- If a formula `k`-divides over a set, then it `k`-divides over every subset. -/
theorem mono (h : φ.DividesWith k b C) (hC : C' ⊆ C) : φ.DividesWith k b C' := by
  obtain ⟨c, hc, hk⟩ := h
  exact ⟨c, fun i => (hc i).mono hC, hk⟩

theorem of_conjOver (h : φ.DividesWith k b C) (hb : L.ConjOver C b b') :
    φ.DividesWith k b' C := by
  obtain ⟨c, hc, hk⟩ := h
  exact ⟨c, fun i => hb.symm.trans (hc i), hk⟩

/-- An automorphism preserves that a formula `k`-divides. -/
theorem image (h : φ.DividesWith k b C) (σ : 𝕄 ≃[L] 𝕄) :
    φ.DividesWith k (σ ∘ b) (σ '' C) := by
  obtain ⟨c, hc, hk⟩ := h
  refine ⟨fun i => σ ∘ c i, fun i => (hc i).image σ, fun s hs => ?_⟩
  rintro ⟨a, ha⟩
  exact hk s hs ⟨σ.symm ∘ a, fun i hi => (σ.realize_sumElim_symm a _).2 (ha i hi)⟩

/-- If `φ(x; b)` `k`-divides over `C`, then no tuple from `C` satisfies this formula. -/
theorem not_realize (h : φ.DividesWith k b C) {a : Fin n → 𝕄} (ha : ∀ i, a i ∈ C) :
    ¬ φ.Realize (Sum.elim a b) := by
  obtain ⟨c, hc, hk⟩ := h
  refine fun hφ => hk (Finset.range k) (Finset.card_range k) ⟨a, fun i _ => ?_⟩
  have := ((hc i).realize_iff (φ.relabel Sum.swap) ha).1
    (by rwa [Formula.realize_relabel, Sum.elim_swap])
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

end Formula.DividesWith

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- If `φ(x; b)` `k`-divides over the small set `C`, then this is witnessed by a sequence that
starts with `b` and that is indiscernible over `C`. -/
theorem Formula.DividesWith.exists_isIndiscernibleSeq [SmallerThan κ C] (h : φ.DividesWith k b C) :
    ∃ c : ℕ → Fin m → 𝕄, L.IsIndiscernibleSeq C c ∧ c 0 = b ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : Fin n → 𝕄, ∀ i ∈ s, φ.Realize (Sum.elim a (c i)) := by
  obtain ⟨c, hc, hk⟩ := h
  obtain ⟨c', hc'⟩ := exists_isExtraction L c C
  obtain ⟨σ, hσ, h₀⟩ := (hc'.conjOver hc Subset.rfl 0).symm
  refine ⟨fun i => σ ∘ c' i, ?_, h₀, fun s hs => ?_⟩
  · simpa only [hσ.image_eq] using hc'.isIndiscernibleSeq.image σ
  · rintro ⟨a, ha⟩
    -- the formula that says that the formulas with numbers in `s` have a common solution
    obtain ⟨g, hg, h₁⟩ := hc'.exists_strictMono_realize (δ := Fin 0) (d := Fin.elim0)
      ((φ.commonSolution s).relabel fun p => Sum.inr ((p.1 : ℕ), p.2)) (fun i => i.elim0) (by
        rw [Formula.realize_relabel, Formula.realize_commonSolution]
        exact ⟨σ.symm ∘ a, fun i => (σ.realize_sumElim_symm a _).2 (ha i i.2)⟩)
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at h₁
    obtain ⟨a', ha'⟩ := h₁
    refine hk (s.map ⟨g, hg.injective⟩) (by simpa using hs) ⟨a', fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact ha' ⟨j, hj⟩

/-- **Finite character.** If `φ(x; b)` `k`-divides over every finite subset of the small set `C`,
then it `k`-divides over `C`. -/
theorem Formula.dividesWith_of_forall_finite [SmallerThan κ C]
    (h : ∀ C₀ ⊆ C, C₀.Finite → φ.DividesWith k b C₀) : φ.DividesWith k b C := by
  classical
  -- the conditions on the sequence: the type over `C`, and the inconsistency of `k` formulas
  let P := {p : Σ r, L.Formula (Fin m ⊕ Fin r) × (Fin r → C) //
    p.2.1.Realize (Sum.elim b fun i => (p.2.2 i : 𝕄))}
  let ψ : (ℕ × P) ⊕ {s : Finset ℕ // s.card = k} → L.Formula ((ℕ × Fin m) ⊕ C) :=
    Sum.elim (fun p => p.2.1.2.1.relabel (Sum.map (Prod.mk p.1) p.2.1.2.2))
      fun s => ((φ.commonSolution s.1).relabel fun p => Sum.inl ((p.1 : ℕ), p.2)).not
  have hψ₁ (c : ℕ × Fin m → 𝕄) (i : ℕ) (p : P) :
      (ψ (.inl (i, p))).Realize (Sum.elim c ((↑) : C → 𝕄)) ↔
        p.1.2.1.Realize (Sum.elim (fun j => c (i, j)) fun j => (p.1.2.2 j : 𝕄)) := by
    simp only [ψ, Sum.elim_inl, Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  have hψ₂ (c : ℕ × Fin m → 𝕄) (s : {s : Finset ℕ // s.card = k}) :
      (ψ (.inr s)).Realize (Sum.elim c ((↑) : C → 𝕄)) ↔
        ¬ ∃ a : Fin n → 𝕄, ∀ i ∈ s.1, φ.Realize (Sum.elim a fun j => c (i, j)) := by
    simp only [ψ, Sum.elim_inr, Formula.realize_not, Formula.realize_relabel,
      Formula.realize_commonSolution]
    exact not_congr ⟨fun ⟨a, ha⟩ => ⟨a, fun i hi => ha ⟨i, hi⟩⟩,
      fun ⟨a, ha⟩ => ⟨a, fun i => ha i i.2⟩⟩
  have hfin (t : Finset ((ℕ × P) ⊕ {s : Finset ℕ // s.card = k})) :
      ∃ c : ℕ × Fin m → 𝕄, ∀ i ∈ t, (ψ i).Realize (Sum.elim c ((↑) : C → 𝕄)) := by
    -- only finitely many elements of `C` occur in the given conditions
    let C₀ : (ℕ × P) ⊕ {s : Finset ℕ // s.card = k} → Set 𝕄 :=
      Sum.elim (fun p => range fun j => (p.2.1.2.2 j : 𝕄)) fun _ => ∅
    have hC₀ (i) : C₀ i ⊆ C ∧ (C₀ i).Finite := by
      rcases i with p | s
      · exact ⟨range_subset_iff.2 fun j => (p.2.1.2.2 j).2, finite_range _⟩
      · exact ⟨empty_subset _, finite_empty⟩
    obtain ⟨c, hc, hk⟩ := h (⋃ i ∈ t, C₀ i) (iUnion₂_subset fun i _ => (hC₀ i).1)
      (t.finite_toSet.biUnion fun i _ => (hC₀ i).2)
    refine ⟨fun p => c p.1 p.2, fun i hi => ?_⟩
    rcases i with ⟨i, p⟩ | s
    · exact (hψ₁ _ i p).2 (((hc i).realize_iff _ fun j => mem_biUnion hi ⟨j, rfl⟩).1 p.2)
    · exact (hψ₂ _ s).2 (hk s.1 s.2)
  obtain ⟨c, hc⟩ := exists_forall_realize_of_finset hfin
  refine ⟨fun i j => c (i, j), fun i => conjOver_of_forall_realize fun r l χ f d hd hχ => ?_,
    fun s hs => (hψ₂ c ⟨s, hs⟩).1 (hc _)⟩
  have := (hψ₁ c i ⟨⟨l, χ.relabel (Sum.map f id), fun j => ⟨d j, hd j⟩⟩, by
    rwa [Formula.realize_relabel, Sum.elim_comp_map]⟩).1 (hc _)
  rwa [Formula.realize_relabel, Sum.elim_comp_map] at this

/-- **Limits.** Let `x` be a small tuple, `φ(x_f; y)` a formula whose parameters are the entries
`x_f` of `x`, and `s` a set of places in `x`. If the formula `k`-divides over the entries at the
places in `s` for almost all tuples `x` with respect to an ultrafilter, then this is also true for
every tuple that realizes the limit type of the ultrafilter over the empty set. -/
theorem Formula.DividesWith.of_realizesLimit {γ : Type u₁} [SmallerThan κ γ]
    {𝒰 : Ultrafilter (γ → 𝕄)} {a : γ → 𝕄} (h : L.RealizesLimit 𝒰 ∅ a) {f : Fin m → γ} {s : Set γ}
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, φ.DividesWith k (x ∘ f) (x '' s)) :
    φ.DividesWith k (a ∘ f) (a '' s) := by
  have : SmallerThan κ s := .of_injective _ Subtype.val_injective
  have : Nonempty (ℕ → Fin m → 𝕄) := h𝒰.exists.elim fun _ ⟨c, _⟩ => ⟨c⟩
  -- we add the sequences that witness dividing to the tuples
  choose! c hc hk using fun (x : γ → 𝕄) (hx : φ.DividesWith k (x ∘ f) (x '' s)) => hx
  let F : (γ → 𝕄) → γ ⊕ ℕ × Fin m → 𝕄 := fun x => Sum.elim x fun p => c x p.1 p.2
  obtain ⟨z, hz⟩ := exists_realizesLimit L (𝒰.map F) (∅ : Set 𝕄)
  have hz' : L.RealizesLimit 𝒰 ∅ (z ∘ Sum.inl) := by
    have := hz.comp (Sum.inl : γ → γ ⊕ ℕ × Fin m)
    rwa [Ultrafilter.map_map, show (fun x : γ ⊕ ℕ × Fin m → 𝕄 => x ∘ Sum.inl) ∘ F = id from rfl,
      Ultrafilter.map_id] at this
  obtain ⟨σ, hσ, hσz⟩ := hz'.conjOver h
  have key (χ : L.Formula (γ ⊕ ℕ × Fin m)) : χ.Realize (σ ∘ z) ↔ ∀ᶠ x in 𝒰, χ.Realize (F x) := by
    have := (hz.image hσ) (χ.relabel (Sum.inl : _ → (γ ⊕ ℕ × Fin m) ⊕ Fin 0)) Fin.elim0
      fun i => i.elim0
    simp only [Formula.realize_relabel, Sum.elim_comp_inl] at this
    exact this
  have ha : a = fun i => σ (z (.inl i)) := hσz.symm
  refine ⟨fun t j => σ (z (.inr (t, j))), fun t => conjOver_of_forall_realize
    fun n' m' χ g d hd hχ => ?_, fun u hu hx => ?_⟩
  · choose q hq hqd using hd
    obtain rfl : a ∘ q = d := funext hqd
    have h₁ := (key (χ.relabel (Sum.elim (fun i => .inl (f (g i))) fun i => .inl (q i)))).1 (by
      rw [Formula.realize_relabel, Sum.comp_elim]
      rw [ha] at hχ
      exact hχ)
    have h₂ := (key (χ.relabel (Sum.elim (fun i => .inr (t, g i)) fun i => .inl (q i)))).2 (by
      filter_upwards [h₁, h𝒰] with x hx hxd
      rw [Formula.realize_relabel, Sum.comp_elim] at hx ⊢
      exact ((hc x hxd t).comp g).realize_iff χ (fun i => ⟨q i, hq i, rfl⟩) |>.1 hx)
    rw [Formula.realize_relabel, Sum.comp_elim] at h₂
    rw [ha]
    exact h₂
  · have h₁ := (key ((φ.commonSolution u).relabel fun p => .inr ((p.1 : ℕ), p.2))).1 (by
      rw [Formula.realize_relabel, Formula.realize_commonSolution]
      obtain ⟨x, hx⟩ := hx
      exact ⟨x, fun i => hx i i.2⟩)
    obtain ⟨x, hx₁, hx₂⟩ := (h₁.and h𝒰).exists
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at hx₁
    obtain ⟨y, hy⟩ := hx₁
    exact hk x hx₂ u hu ⟨y, fun i hi => hy ⟨i, hi⟩⟩

omit κ

variable (L) in
/-- There are at most `|L| + ℵ₀` pairs that consist of a formula `φ(x; y)`, for a given finite tuple
`x` and any finite tuple `y` of variables, and a number. -/
theorem mk_formula_prod_nat_le (n : ℕ) :
    #((Σ m : ℕ, L.Formula (Fin n ⊕ Fin m)) × ℕ) ≤ max ℵ₀ L.card := by
  have h₀ : ℵ₀ ≤ max ℵ₀ L.card := le_max_left _ _
  have h (m : ℕ) : #(L.Formula (Fin n ⊕ Fin m)) ≤ max ℵ₀ L.card := by
    refine (mk_le_of_injective (f := fun φ : L.Formula (Fin n ⊕ Fin m) =>
      (⟨0, φ⟩ : Σ l, L.BoundedFormula (Fin n ⊕ Fin m) l)) fun φ ψ h =>
        eq_of_heq (Sigma.mk.inj h).2).trans (BoundedFormula.card_le.trans (max_le h₀ ?_))
    refine add_le_of_le h₀ ((lift_lt_aleph0.2 (mk_lt_aleph0 _)).le.trans h₀) ?_
    rw [lift_id'.{0, max u v}]
    exact le_max_right _ _
  rw [mk_prod, lift_id'.{0, max u v}, mk_nat, lift_aleph0, mk_sigma]
  refine mul_le_of_le h₀ ((sum_le_lift_mk_mul_iSup _).trans (mul_le_of_le h₀ ?_ ?_)) h₀
  · simp
  · exact ciSup_le' h

end FirstOrder.Language
