module

public import Formalized.P0050.Source
public import Formalized.Common.GenericallyStable.Commute

/-!
# Dp-rank at most one and two mutually indiscernible sequences

Let `p(x)` be a partial type of dp-rank at most one in the theory `T`, and let `𝕄` be a saturated
model of `T`. If two sequences are mutually indiscernible over a set `B` and `w` realizes `p`,
then the first two members of one of the two sequences have the same type over `B` and `w`
(`P0158.sameTypeOver_or`). In the usual definition of the dp-rank one of the two sequences is
indiscernible over `B` and `w`; the statement here is what is used later, and the general one
follows by applying it to sequences of tuples of members.

The proof uses the description of the dp-rank by one indiscernible sequence and cuts
(`P0050.Source.exists_cuts`).
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A formula with parameters from a set `C` uses only finitely many of them. -/
theorem exists_formula_fin {β : Type*} {C : Set M} (φ : L.Formula (β ⊕ C)) :
    ∃ (n : ℕ) (χ : L.Formula (β ⊕ Fin n)) (c : Fin n → M), (∀ i, c i ∈ C) ∧
      ∀ x : β → M, χ.Realize (Sum.elim x c) ↔ φ.Realize (Sum.elim x fun s : C => (s : M)) := by
  classical
  let t : Finset C := φ.freeVarFinset.toRight
  let e : t ≃ Fin t.card := t.equivFin
  let c : Fin t.card → M := fun i => ((e.symm i : t) : C)
  let g : φ.freeVarFinset → β ⊕ Fin t.card := fun x =>
    match x with
    | ⟨.inl k, _⟩ => .inl k
    | ⟨.inr s, hs⟩ => .inr (e ⟨s, Finset.mem_toRight.2 hs⟩)
  let χ : L.Formula (β ⊕ Fin t.card) := φ.restrictFreeVar g
  have hg : ∀ (x : β → M) (z : φ.freeVarFinset),
      Sum.elim x c (g z) = Sum.elim x (fun s : C => (s : M)) z := by
    rintro x ⟨k | s, hz⟩
    · rfl
    · simp [g, c]
  exact ⟨t.card, χ, c, fun i => ((e.symm i : t) : C).2, fun x =>
    BoundedFormula.realize_restrictFreeVar _ (hg x)⟩

/-- If two tuples do not have the same type over `B` and a finite tuple `w`, then this is shown
by a formula with finitely many parameters from `B`. -/
theorem exists_formula_of_not_sameTypeOver {β : Type*} {l : ℕ} {B : Set M} {w : Fin l → M}
    {x y : β → M} (h : ¬ L.SameTypeOver (B ∪ Set.range w) x y) :
    ∃ (δ : Type) (_ : Finite δ) (b : δ → M) (χ : L.Formula (β ⊕ (δ ⊕ Fin l))), (∀ i, b i ∈ B) ∧
      χ.Realize (Sum.elim x (Sum.elim b w)) ∧ ¬ χ.Realize (Sum.elim y (Sum.elim b w)) := by
  classical
  -- a formula that is true for `x` and false for `y`
  have h1 : ∃ φ : L.Formula (β ⊕ (B ∪ Set.range w : Set M)),
      φ.Realize (Sum.elim x fun s => (s : M)) ∧ ¬ φ.Realize (Sum.elim y fun s => (s : M)) := by
    by_contra hcon
    push Not at hcon
    refine h fun φ => ⟨hcon φ, fun hy => ?_⟩
    by_contra hx
    exact (Formula.realize_not.1 (hcon φ.not (Formula.realize_not.2 hx))) hy
  obtain ⟨φ, hφx, hφy⟩ := h1
  obtain ⟨n, χ, c, hc, hχ⟩ := exists_formula_fin φ
  let I := {i : Fin n // c i ∈ B}
  have hk : ∀ i : Fin n, c i ∉ B → ∃ k, w k = c i := fun i hi => (hc i).resolve_left hi
  choose k hk using hk
  let θ : L.Formula (β ⊕ (I ⊕ Fin l)) := χ.relabel (Sum.elim (fun z => .inl z) fun i =>
    if h : c i ∈ B then .inr (.inl ⟨i, h⟩) else .inr (.inr (k i h)))
  have hθ : ∀ z : β → M, θ.Realize (Sum.elim z (Sum.elim (fun i : I => c i.1) w)) ↔
      χ.Realize (Sum.elim z c) := by
    intro z
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext s
    rcases s with s | i
    · rfl
    · by_cases h : c i ∈ B <;> simp [h, hk]
  refine ⟨I, inferInstance, fun i => c i.1, θ, fun i => i.2, ?_, ?_⟩
  · rw [hθ, hχ]
    exact hφx
  · rw [hθ, hχ]
    exact hφy

section Main

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- **Dp-rank at most one.** Let `p` have dp-rank at most one, let `w` realize `p` in the saturated
model `𝕄`, and let the two sequences `a 0` and `a 1` be mutually indiscernible over `B`. Then the
first two members of one of them have the same type over `B` and `w`. -/
theorem sameTypeOver_or (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {w : Fin l → 𝕄} (hw : ∀ χ ∈ p, χ.Realize w) {β : Type}
    (hβ : lift.{max u v} #β < lift.{0} κ) {B : Set 𝕄} {a : Fin 2 → ℕ → β → 𝕄}
    (ha : L.MutuallyIndiscernible B a) :
    L.SameTypeOver (B ∪ Set.range w) (a 0 0) (a 0 1) ∨
      L.SameTypeOver (B ∪ Set.range w) (a 1 0) (a 1 1) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨δ₁, _, b₁, χ₁, hb₁, hχ₁, hχ₁'⟩ := exists_formula_of_not_sameTypeOver hcon.1
  obtain ⟨δ₂, _, b₂, χ₂, hb₂, hχ₂, hχ₂'⟩ := exists_formula_of_not_sameTypeOver hcon.2
  let δ := δ₁ ⊕ δ₂
  let b₀ : δ → 𝕄 := Sum.elim b₁ b₂
  have hb₀ : ∀ i, b₀ i ∈ B := by
    rintro (i | i)
    exacts [hb₁ i, hb₂ i]
  let Jt := (Fin 2 × β) ⊕ δ
  let E : ℕ → Jt → 𝕄 := fun n => Sum.elim (fun x => a x.1 n x.2) b₀
  -- the indices in the two rows can be moved
  have hgen : ∀ {K Kb : Type} (e e' : Fin 2 → K → ℕ),
      (∀ i k k', e i k < e i k' ↔ e' i k < e' i k') →
      L.SameType
        (Sum.elim (fun x : Fin 2 × K × β => a x.1 (e x.1 x.2.1) x.2.2) fun y : Kb × δ => b₀ y.2)
        (Sum.elim (fun x : Fin 2 × K × β => a x.1 (e' x.1 x.2.1) x.2.2)
          fun y : Kb × δ => b₀ y.2) := by
    intro K Kb e e' he
    have h1 := (ha.sameTypeOver he).sumElim (d := fun y : Kb × δ => b₀ y.2) fun y => hb₀ y.2
    exact sameTypeOver_empty_iff.1 (h1.mono (Set.empty_subset B))
  have hE : L.IsIndiscernibleSeq ∅ E := by
    rw [isIndiscernibleSeq_empty_iff]
    intro n f f' hf hf'
    have h1 := (hgen (K := Fin n) (Kb := Fin n) (fun _ k => f k) (fun _ k => f' k)
      fun i k k' => by rw [hf.lt_iff_lt, hf'.lt_iff_lt]).comp
      fun z : Fin n × Jt => match z with
        | (j, .inl (i, y)) => .inl (i, j, y)
        | (j, .inr d) => .inr (j, d)
    convert h1 using 1 <;>
    · funext z
      rcases z with ⟨j, ⟨i, y⟩ | d⟩ <;> rfl
  -- a copy of the sequence that is indexed by the rational numbers
  have hJt : lift.{max u v} #Jt < lift.{0} κ :=
    lift_mk_sum_lt hκ.le (lift_mk_prod_lt hκ.le (lift_mk_lt_of_finite hκ.le) hβ)
      (lift_mk_lt_of_finite hκ.le)
  have hQJt : lift.{max u v} #(ℚ × Jt) < lift.{0} κ :=
    lift_mk_prod_lt hκ.le (lift_mk_lt_of_countable hκ) hJt
  obtain ⟨E', hE', -, hEM⟩ := h𝕄.exists_isIndiscernibleSeq' hκ.le (N := 𝕄) rfl E hQJt
  have h4 : L.SameType (fun z : Fin 4 × Jt => E z.1 z.2)
      fun z : Fin 4 × Jt => E' ((z.1 : ℕ) : ℚ) z.2 :=
    SameType.of_forall_imp fun ψ hψ => hEM 4 ψ (fun f hf =>
      ((isIndiscernibleSeq_empty_iff.1 hE 4 (fun i => (i : ℕ)) f (fun i j hij => hij) hf) ψ).1 hψ)
      (fun i : Fin 4 => ((i : ℕ) : ℚ)) fun i j hij => by
        have : (i : ℕ) < (j : ℕ) := hij
        simp only
        exact_mod_cast this
  -- the first two members of the first row, and the members 2 and 3 of the second row
  let e' : Fin 2 → Fin 2 → ℕ := fun i k => if i = 0 then (k : ℕ) else (k : ℕ) + 2
  have he' : ∀ i k, e' i k < 4 := fun i k => by
    simp only [e']
    split_ifs <;> omega
  let r : (Fin 2 × Fin 2 × β) ⊕ ((Fin 2 × Fin 2) × δ) → Fin 4 × Jt :=
    Sum.elim (fun x => (⟨e' x.1 x.2.1, he' _ _⟩, .inl (x.1, x.2.2)))
      fun y => (⟨e' y.1.1 y.1.2, he' _ _⟩, .inr y.2)
  let T₀ : (Fin 2 × Fin 2 × β) ⊕ ((Fin 2 × Fin 2) × δ) → 𝕄 :=
    Sum.elim (fun x => a x.1 (x.2.1 : ℕ) x.2.2) fun y => b₀ y.2
  let T₁' : (Fin 2 × Fin 2 × β) ⊕ ((Fin 2 × Fin 2) × δ) → 𝕄 :=
    (fun z : Fin 4 × Jt => E' ((z.1 : ℕ) : ℚ) z.2) ∘ r
  have hT : L.SameType T₀ T₁' := by
    have h1 := hgen (K := Fin 2) (Kb := Fin 2 × Fin 2) (fun _ k => (k : ℕ)) e' fun i k k' => by
      simp only [e']
      split_ifs <;> simp
    have h2 := h4.comp r
    refine h1.trans ?_
    convert h2 using 1
    funext z
    rcases z with ⟨i, k, y⟩ | ⟨⟨i, k⟩, d⟩ <;> rfl
  have hι₀ : lift.{max u v} #((Fin 2 × Fin 2 × β) ⊕ ((Fin 2 × Fin 2) × δ)) < lift.{0} κ :=
    lift_mk_sum_lt hκ.le
      (lift_mk_prod_lt hκ.le (lift_mk_lt_of_finite hκ.le)
        (lift_mk_prod_lt hκ.le (lift_mk_lt_of_finite hκ.le) hβ))
      (lift_mk_lt_of_finite hκ.le)
  obtain ⟨w', hw'⟩ := h𝕄.exists_sameType_sumElim hκ.le hι₀ (lift_mk_lt_of_finite hκ.le) hT w
  have hw'p : ∀ χ ∈ p, χ.Realize w' := fun χ hχ => by
    have := (hw' (χ.relabel Sum.inr)).1 (by
      rw [Formula.realize_relabel]
      exact hw χ hχ)
    rwa [Formula.realize_relabel] at this
  -- formulas about one member of the sequence
  have tr : ∀ (i k : Fin 2) {δ' : Type} (inj : δ' → δ) (χ : L.Formula (β ⊕ (δ' ⊕ Fin l))),
      χ.Realize (Sum.elim (a i k) (Sum.elim (b₀ ∘ inj) w)) ↔
        (χ.relabel (Sum.elim (fun y => Sum.inl (Sum.inl (i, y)))
          (Sum.elim (fun j => Sum.inl (Sum.inr (inj j))) fun t => Sum.inr t))).Realize
          (Sum.elim (E' ((e' i k : ℕ) : ℚ)) w') := by
    intro i k δ' inj χ
    have h1 := hw' (χ.relabel (Sum.elim (fun y => Sum.inl (Sum.inl (i, k, y)))
      (Sum.elim (fun j => Sum.inl (Sum.inr ((i, k), inj j))) fun t => Sum.inr t)))
    rw [Formula.realize_relabel, Formula.realize_relabel] at h1
    rw [Formula.realize_relabel]
    convert h1 using 2 <;>
    · funext z
      rcases z with y | j | t <;> rfl
  let χ₁' : L.Formula (Jt ⊕ Fin l) := χ₁.relabel (Sum.elim (fun y => Sum.inl (Sum.inl (0, y)))
    (Sum.elim (fun j => Sum.inl (Sum.inr (Sum.inl j))) fun t => Sum.inr t))
  let χ₂' : L.Formula (Jt ⊕ Fin l) := χ₂.relabel (Sum.elim (fun y => Sum.inl (Sum.inl (1, y)))
    (Sum.elim (fun j => Sum.inl (Sum.inr (Sum.inr j))) fun t => Sum.inr t))
  have c0 : χ₁'.Realize (Sum.elim (E' 0) w') := by
    have := (tr 0 0 Sum.inl χ₁).1 hχ₁
    simpa [e', χ₁'] using this
  have c1 : ¬ χ₁'.Realize (Sum.elim (E' 1) w') := fun hc => hχ₁' ((tr 0 1 Sum.inl χ₁).2 (by
    simpa [e', χ₁'] using hc))
  have c2 : χ₂'.Realize (Sum.elim (E' 2) w') := by
    have := (tr 1 0 Sum.inr χ₂).1 hχ₂
    simpa [e', χ₂'] using this
  have c3 : ¬ χ₂'.Realize (Sum.elim (E' 3) w') := fun hc => hχ₂' ((tr 1 1 Sum.inr χ₂).2 (by
    have h3 : ((1 : ℕ) : ℚ) + 2 = 3 := by norm_num
    simpa [e', h3, χ₂'] using hc))
  -- at most one cut
  obtain ⟨C, hC, hsame⟩ := P0050.Source.exists_cuts hκ h𝕄 h hw'p hJt hE'
  have cut : ∀ x y : ℚ, x < y → ¬ P0050.Source.SameCut C x y →
      ∃ c ∈ C, (x : ℝ) ≤ c ∧ c ≤ (y : ℝ) := by
    intro x y hxy hn
    by_contra hcon
    push Not at hcon
    refine hn fun c hc => ?_
    have hxy' : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
    by_cases h1 : (x : ℝ) ≤ c
    · have h2 := hcon c hc h1
      exact ⟨⟨fun h => absurd (le_antisymm h h1 ▸ h2 : (y : ℝ) < x) (not_lt.2 hxy'.le),
        fun h => absurd h (not_le.2 h2)⟩, ⟨fun _ => by linarith, fun _ => h1⟩⟩
    · rw [not_le] at h1
      exact ⟨⟨fun _ => by linarith, fun _ => h1.le⟩,
        ⟨fun h => absurd h (not_le.2 h1), fun h => absurd h (not_le.2 (h1.trans hxy'))⟩⟩
  obtain ⟨c, hc, hc0, hc1⟩ := cut 0 1 zero_lt_one fun hs =>
    c1 (((hsame 0 1 hs).realize_iff χ₁' w' fun i => ⟨i, rfl⟩).1 c0)
  obtain ⟨c', hc', hc2, hc3⟩ := cut 2 3 (by norm_num) fun hs =>
    c3 (((hsame 2 3 hs).realize_iff χ₂' w' fun i => ⟨i, rfl⟩).1 c2)
  have hcc' := Set.encard_le_one_iff.1 (by exact_mod_cast hC) c c' hc hc'
  rw [hcc'] at hc1
  norm_num at hc1 hc2
  linarith

end Main

end P0158
