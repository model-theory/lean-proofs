module

public import Formalized.Common.VCDensity

/-!
# Finitely many formulas are coded by one formula

I. Kaplan, A. Onshuus and A. Usvyatsov define the VC-density for finite sets of formulas
`φ₁(x; y), …, φₖ(x; y)`: one counts the types over a finite set `B` in all these formulas together.
Such a set is coded by the single formula

`ψ(x; y, u, u₁, …, uₖ)`: for all `i`, if `u = uᵢ`, then `φᵢ(x; y)`.

If a structure has two different elements `c₀` and `c₁`, then `φᵢ(x; b)` is equivalent to
`ψ(x; b, c₀, c₁, …, c₀, …, c₁)` with `c₀` at the place `i`. So a bound for the number of types in
the formula `ψ` gives a bound for the formulas `φᵢ`, with the same exponent.

* `P0158.combine`: the formula `ψ`.
* `P0158.exists_ncard_range_le_of_hasVCExponent`: the bound.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w

namespace P0158

variable {L : Language.{u, v}} {α : Type} {m k : ℕ}

/-- The formula `ψ(x; y, u, u₁, …, uₖ)` that says: for all `i`, if `u = uᵢ`, then `φᵢ(x; y)`. -/
noncomputable def combine (φ : Fin k → L.Formula (α ⊕ Fin m)) :
    L.Formula (α ⊕ Fin (m + (1 + k))) :=
  BoundedFormula.iInf fun i : Fin k =>
    ((Term.var (.inr (Fin.natAdd m (Fin.castAdd k 0)))).equal
      (Term.var (.inr (Fin.natAdd m (Fin.natAdd 1 i))))).imp
      ((φ i).relabel (Sum.map id (Fin.castAdd (1 + k))))

variable {M : Type w} [L.Structure M]

theorem realize_combine (φ : Fin k → L.Formula (α ⊕ Fin m)) (a : α → M) (b : Fin m → M)
    (c : Fin 1 → M) (s : Fin k → M) :
    (combine φ).Realize (Sum.elim a (Fin.append b (Fin.append c s))) ↔
      ∀ i, c 0 = s i → (φ i).Realize (Sum.elim a b) := by
  have h : (Sum.elim a (Fin.append b (Fin.append c s)) ∘ Sum.map id (Fin.castAdd (1 + k))) =
      Sum.elim a b := by
    funext x
    rcases x with x | x <;> simp
  simp only [combine, Formula.Realize, BoundedFormula.realize_iInf, BoundedFormula.realize_imp]
  refine forall_congr' fun i => ?_
  have h1 : (((Term.var (.inr (Fin.natAdd m (Fin.castAdd k 0)))).equal
      (Term.var (.inr (Fin.natAdd m (Fin.natAdd 1 i)))) :
        L.Formula (α ⊕ Fin (m + (1 + k))))).Realize
      (Sum.elim a (Fin.append b (Fin.append c s))) ↔ c 0 = s i := by
    simp [Formula.realize_equal]
  have h2 := Formula.realize_relabel (φ := φ i) (g := Sum.map id (Fin.castAdd (1 + k)))
    (v := Sum.elim a (Fin.append b (Fin.append c s)))
  rw [h] at h2
  exact imp_congr h1 h2

/-- The tuple `(b, c₀, c₁, …, c₀, …, c₁)` with `c₀` at the place `i`. -/
def code (c₀ c₁ : M) (b : Fin m → M) (i : Fin k) : Fin (m + (1 + k)) → M :=
  Fin.append b (Fin.append (fun _ : Fin 1 => c₀) fun j => if j = i then c₀ else c₁)

theorem realize_combine_code (φ : Fin k → L.Formula (α ⊕ Fin m)) {c₀ c₁ : M} (hc : c₀ ≠ c₁)
    (a : α → M) (b : Fin m → M) (i : Fin k) :
    (combine φ).Realize (Sum.elim a (code c₀ c₁ b i)) ↔ (φ i).Realize (Sum.elim a b) := by
  rw [code, realize_combine]
  constructor
  · intro h
    exact h i (by simp)
  · intro h j hj
    by_cases hji : j = i
    · exact hji ▸ h
    · simp [hji, hc] at hj

/-- In one structure: the number of types over `B` in the formulas `φᵢ` together is at most the
number of types in the formula `combine φ` over a set with at most `k * |B|` elements. -/
theorem exists_finset_ncard_range_le [Nonempty M] (φ : Fin k → L.Formula (α ⊕ Fin m))
    (hk : 0 < k) (B : Finset (Fin m → M)) (hB : B.Nonempty) :
    ∃ B' : Finset (Fin (m + (1 + k)) → M), B'.Nonempty ∧ B'.card ≤ k * B.card ∧
      (Set.range fun (a : α → M) (i : Fin k) =>
        (φ i).typeOver (B : Set (Fin m → M)) a).ncard ≤ max 1
        (Set.range ((combine φ).typeOver (M := M) (B' : Set (Fin (m + (1 + k)) → M)))).ncard := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨c₀⟩ := ‹Nonempty M›
  have key : ∀ c₁ : M, ∃ B' : Finset (Fin (m + (1 + k)) → M), B'.Nonempty ∧
      B'.card ≤ k * B.card ∧ ∀ b ∈ B, ∀ i, code c₀ c₁ b i ∈ B' := by
    intro c₁
    refine ⟨(B ×ˢ Finset.univ).image fun q : (Fin m → M) × Fin k => code c₀ c₁ q.1 q.2,
      (hB.product Finset.univ_nonempty).image _, ?_, fun b hb i => ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    · exact Finset.mem_image.2 ⟨(b, i), by simpa using hb, rfl⟩
  by_cases hM : ∃ c₁ : M, c₀ ≠ c₁
  · obtain ⟨c₁, hc⟩ := hM
    obtain ⟨B', hB', hcard, hmem⟩ := key c₁
    refine ⟨B', hB', hcard, le_max_of_le_right ?_⟩
    let F : Set (Fin (m + (1 + k)) → M) → Fin k → Set (Fin m → M) :=
      fun S i => {b | b ∈ B ∧ code c₀ c₁ b i ∈ S}
    have hF : (Set.range fun (a : α → M) (i : Fin k) =>
        (φ i).typeOver (B : Set (Fin m → M)) a) =
        F '' Set.range ((combine φ).typeOver (M := M) (B' : Set (Fin (m + (1 + k)) → M))) := by
      rw [← Set.range_comp]
      congr 1
      funext a i
      ext b
      simp only [Formula.mem_typeOver, Finset.mem_coe, Function.comp_apply, F, Set.mem_ofPred_eq,
        realize_combine_code φ hc]
      exact ⟨fun h => ⟨h.1, hmem b h.1 i, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [hF]
    refine Set.ncard_image_le (Set.Finite.subset (B'.finite_toSet.powerset) ?_)
    rintro _ ⟨a, rfl⟩ b hb
    exact hb.1
  · obtain ⟨B', hB', hcard, -⟩ := key c₀
    refine ⟨B', hB', hcard, le_max_of_le_left ?_⟩
    have hsub : Subsingleton M := ⟨fun x y => by
      by_contra hxy
      exact hM (by
        by_cases hx : c₀ = x
        · exact ⟨y, hx ▸ hxy⟩
        · exact ⟨x, hx⟩)⟩
    refine Set.ncard_le_one_iff_subsingleton.2 ?_
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    rw [Subsingleton.elim a a']

variable {T : L.Theory}

/-- If `r ≥ 0` is a possible exponent for the formula `combine φ`, then there are at most
`C * |B| ^ r` types over `B` in the formulas `φᵢ` together, for every finite nonempty set `B`. -/
theorem exists_ncard_range_le_of_hasVCExponent {ι : Type} [Finite ι]
    (φ : ι → L.Formula (α ⊕ Fin m)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (k : ℕ) (ψ : Fin k → L.Formula (α ⊕ Fin m)), T.HasVCExponent (combine ψ) r) :
    ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (B : Finset (Fin m → M)), B.Nonempty →
        ((Set.range fun (a : α → M) (i : ι) => (φ i).typeOver (B : Set (Fin m → M)) a).ncard :
          ℝ) ≤ C * (B.card : ℝ) ^ r := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨C₀, hC₀⟩ := h k fun j => φ (e.symm j)
  refine ⟨max 1 (max C₀ 0 * (k : ℝ) ^ r), fun M _ _ _ B hB => ?_⟩
  have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hBr : (1 : ℝ) ≤ (B.card : ℝ) ^ r := Real.one_le_rpow hB1 hr
  have hone : (1 : ℝ) ≤ max 1 (max C₀ 0 * (k : ℝ) ^ r) * (B.card : ℝ) ^ r :=
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hBr)
  have hle : (Set.range fun (a : α → M) (i : ι) =>
      (φ i).typeOver (B : Set (Fin m → M)) a).ncard ≤
      (Set.range fun (a : α → M) (j : Fin k) =>
        (φ (e.symm j)).typeOver (B : Set (Fin m → M)) a).ncard := by
    have : (Set.range fun (a : α → M) (i : ι) => (φ i).typeOver (B : Set (Fin m → M)) a) =
        (fun (f : Fin k → Set (Fin m → M)) (i : ι) => f (e i)) ''
          (Set.range fun (a : α → M) (j : Fin k) =>
            (φ (e.symm j)).typeOver (B : Set (Fin m → M)) a) := by
      rw [← Set.range_comp]
      congr 1
      funext a i
      simp
    rw [this]
    refine Set.ncard_image_le (Set.Finite.subset
      (Set.Finite.pi' fun _ : Fin k => (B.finite_toSet.powerset)) ?_)
    rintro _ ⟨a, rfl⟩ j b hb
    exact hb.1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine le_trans ?_ hone
    have : (Set.range fun (a : α → M) (j : Fin 0) =>
        (φ (e.symm j)).typeOver (B : Set (Fin m → M)) a).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.2 fun _ _ _ _ => Subsingleton.elim _ _
    exact_mod_cast hle.trans this
  · obtain ⟨B', hB', hcard, hn⟩ := exists_finset_ncard_range_le (fun j => φ (e.symm j)) hk B hB
    have h1 := hC₀ M B' hB'
    have h2 : C₀ * (B'.card : ℝ) ^ r ≤ max C₀ 0 * (k : ℝ) ^ r * (B.card : ℝ) ^ r := by
      rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) hr
    have h3 : max C₀ 0 * (k : ℝ) ^ r * (B.card : ℝ) ^ r ≤
        max 1 (max C₀ 0 * (k : ℝ) ^ r) * (B.card : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h4 : ((max 1 (Set.range ((combine fun j => φ (e.symm j)).typeOver (M := M)
        (B' : Set (Fin (m + (1 + k)) → M)))).ncard : ℕ) : ℝ) ≤
        max 1 (max C₀ 0 * (k : ℝ) ^ r) * (B.card : ℝ) ^ r := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le hone (h1.trans (h2.trans h3))
    exact (Nat.cast_le.2 (hle.trans hn)).trans h4

end P0158
