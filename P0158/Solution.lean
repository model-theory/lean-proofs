module

public import Formalized.P0158

/-!
# Dp-minimal theories have VC-density one

The theorems of `P0158.Challenge` with their proofs. The definitions come from
`Formalized.Common.IndependenceProperty`, `Formalized.Common.VCMinimal`, `Formalized.Common.DpRank`
and `Formalized.P0158.Defs`, and the proofs from `Formalized.P0158`. The comparison of the two files
checks that the definitions there and those in `P0158.Challenge` are the same.

The last two theorems are not in `P0158.Challenge`. They say that the definitions agree with those
of the paper and of its sources in a monster model `𝕄` of the theory:

* `P0158.hasVCExponentOn_iff_of_isSaturated`: it is enough to count the types over the finite sets
  in `𝕄`.
* `P0158.dpRankLE_one_iff_of_isSaturated`: dp-rank at most `1` means that of any two mutually
  indiscernible sequences in `𝕄` at least one is indiscernible over any given realization of the
  partial type.

For both it is enough that `𝕄` is saturated.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language
open scoped NNReal ENNReal

universe u v

namespace P0158

/-! ### The theorems -/

theorem vcDensity_le_one_of_dpMinimal {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (h : T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1) {m : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m)) :
    T.vcDensityOn ∅ φ ≤ 1 := by
  rw [Theory.vcDensityOn_empty]
  exact vcDensity_le_one hT (Theory.isDpMinimal_iff_dpRankLE.2 h) φ

theorem exists_card_types_le_of_dpMinimal {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (h : T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1) {k m : ℕ}
    (φ : Fin k → L.Formula (Fin 1 ⊕ Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (Fin m → M)),
      B.Nonempty → ((Set.range fun (a : Fin 1 → M) (i : Fin k) => (φ i).typeOver B a).ncard : ℝ) ≤
        C * (B.card : ℝ) ^ (1 + ε) :=
  exists_ncard_range_typeOver_le hT (Theory.isDpMinimal_iff_dpRankLE.2 h) φ hε

theorem iSup_vcDensity_eq_one_of_dpMinimal {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (h : T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1) (M : Type (max u v)) [L.Structure M] [M ⊨ T]
    [Infinite M] : (⨆ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.vcDensityOn ∅ φ) = 1 := by
  simp only [Theory.vcDensityOn_empty]
  exact vc_one_eq hT (Theory.isDpMinimal_iff_dpRankLE.2 h) M

theorem vcDensity_le_one_of_dpRank_le_one {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (hNIP : T.IsNIP) {l m : ℕ} {p : Set (L.Formula (Fin l))} (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin l ⊕ Fin m)) : T.vcDensityOn p φ ≤ 1 :=
  vcDensityOn_le_one hT hNIP hp φ

theorem exists_finite_part_of_dpRank_le_one {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (hNIP : T.IsNIP) {l m : ℕ} {p : Set (L.Formula (Fin l))} (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin l ⊕ Fin m)) {r : ℝ} (hr : 1 < r) :
    ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧
      T.HasVCExponentOn (p₀ : Set (L.Formula (Fin l))) φ r :=
  exists_finset_hasVCExponentOn hT hNIP hp φ hr

/-! ### The definitions in a monster model -/

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}

/-- **The possible exponents.** Let `𝕄` be a saturated model of the complete theory `T`. A real
number `r ≥ 0` is a possible exponent for `φ` with respect to `p` if and only if there is a number
`K` such that, for every finite nonempty set `B` of tuples in `𝕄`, there are at most `K * |B| ^ r`
types over `B` in the formula `φ` that are consistent with `p`. The right side is Definition 1.1 in
V. Guingona and C. D. Hill, *On Vapnik–Chervonenkis density over indiscernible sequences*, Math.
Log. Q. 60 (2014), arXiv:1108.2554v4. -/
theorem hasVCExponentOn_iff_of_isSaturated (hT : T.IsComplete) (hκ : ℵ₀ ≤ κ)
    (h𝕄 : L.IsSaturated κ 𝕄) {φ : L.Formula (Fin l ⊕ Fin m)} {r : ℝ} (hr : 0 ≤ r) :
    T.HasVCExponentOn p φ r ↔ P0050.Source.VCDensityLE 𝕄 p φ r := by
  simp only [P0050.Source.VCDensityLE, P0050.Source.ncard_typesConsistentWith]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun B hB => (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (φ.finite_typesOver p B))).trans
      (hC 𝕄 B hB)⟩
    rintro _ ⟨a, ha, rfl⟩
    exact φ.typeOver_mem_typesOver B ha
  · rintro ⟨K, hK⟩
    refine ⟨max K 0, fun M _ _ _ B hB => ?_⟩
    -- a copy of `B` in `𝕄` with at least as many types
    obtain ⟨B', hcard, hne, hle⟩ := P0050.Source.exists_finset_ncard_le (p := p) (φ := φ) hκ h𝕄
      (hT.models_elementarily_equivalent M 𝕄) B
    have h1 : (B'.card : ℝ) ^ r ≤ (B.card : ℝ) ^ r :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hcard) hr
    exact (Nat.cast_le.2 hle).trans <| (hK B' (hne hB)).trans <|
      mul_le_mul (le_max_left _ _) h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _)

omit [Nonempty 𝕄] [𝕄 ⊨ T] in
/-- Let `b` be an indiscernible sequence that is indexed by the rational numbers, and let `f` and
`g` be two sequences of indices, where `f` is increasing and every `g j` lies on the same side of
all `f i`. Then the members of `b` at the places `f i` form a sequence that is indiscernible over
the members at the places `g j`. -/
private theorem isIndiscernibleSeq_comp_over {N : ℕ} {b : ℚ → Fin N → 𝕄}
    (hb : L.IsIndiscernibleSeq ∅ b) {f g : ℕ → ℚ} (hf : StrictMono f)
    (h₁ : ∀ i i' j, f i < g j ↔ f i' < g j) (h₂ : ∀ i i' j, g j < f i ↔ g j < f i') :
    L.IsIndiscernibleSeq (Set.range (Function.uncurry fun k => b (g k))) fun k => b (f k) := by
  rw [isIndiscernibleSeq_iff_sameTypeOver]
  intro n c c' hc hc'
  have := sameTypeOver_empty_iff.1 (hb.sameTypeOver (J := Fin n ⊕ ℕ) (e := Sum.elim (f ∘ c) g)
    (e' := Sum.elim (f ∘ c') g) ?_)
  · refine sameTypeOver_range_iff.2 ?_
    convert this.comp (Sum.elim (fun x : Fin n × Fin N => (Sum.inl x.1, x.2))
      fun x : ℕ × Fin N => (Sum.inr x.1, x.2)) using 1 <;>
    · funext x
      rcases x with x | x <;> rfl
  · rintro (i | i) (j | j)
    · simp [hf.lt_iff_lt, hc.lt_iff_lt, hc'.lt_iff_lt]
    · exact h₁ _ _ _
    · exact h₂ _ _ _
    · exact Iff.rfl

/-- **Dp-rank at most `1`.** Let `𝕄` be a `κ`-saturated model of the complete theory `T`, where `κ`
is uncountable. The partial type `p` has dp-rank at most `1` in the sense of `P0158.Challenge` if
and only if, for every realization `e` of `p` in `𝕄` and any two sequences `s` and `t` of tuples
each of which is indiscernible over the other one, at least one of them is indiscernible over `e`.
The right side is Definition 2.1 in I. Kaplan, A. Onshuus and A. Usvyatsov, *Additivity of the
dp-rank*, Trans. Amer. Math. Soc. 365 (2013), arXiv:1109.1601v2, for partial types without
parameters and for the number `1`. -/
theorem dpRankLE_one_iff_of_isSaturated (hT : T.IsComplete) (hκ : ℵ₀ < κ)
    (h𝕄 : L.IsSaturated κ 𝕄) :
    T.DpRankLE p 1 ↔ ∀ e : Fin l → 𝕄, (∀ χ ∈ p, χ.Realize e) →
      ∀ (n₁ n₂ : ℕ) (s : ℕ → Fin n₁ → 𝕄) (t : ℕ → Fin n₂ → 𝕄),
        L.IsIndiscernibleSeq (Set.range (Function.uncurry t)) s →
        L.IsIndiscernibleSeq (Set.range (Function.uncurry s)) t →
          L.IsIndiscernibleSeq (Set.range e) s ∨ L.IsIndiscernibleSeq (Set.range e) t := by
  constructor
  · intro h e he n₁ n₂ s t hs ht
    have := isIndiscernibleSeq_or hκ h𝕄 h he (B := ∅) (s := s) (t := t)
      (by rwa [Set.empty_union]) (by rwa [Set.empty_union])
    rwa [Set.empty_union] at this
  · intro h
    refine (P0050.Source.dpRankLE_iff hT hκ h𝕄).2 fun e he N b hb => ?_
    -- the type of `b q` over `e`
    let P (q : ℚ) : Set (L.Formula (Fin N ⊕ Fin l)) := {ψ | ψ.Realize (Sum.elim (b q) e)}
    refine ⟨P0050.Source.jumps P, not_lt.1 fun hlt => ?_, fun i j hij =>
      sameTypeOver_range_iff.2 fun ψ => Set.ext_iff.1 (P0050.Source.eq_of_sameCut hij) ψ⟩
    -- otherwise this type changes near two real numbers `x < y`
    obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y : ℝ, x ∈ P0050.Source.jumps P ∧ y ∈ P0050.Source.jumps P ∧
        x < y := by
      obtain ⟨x, y, hx, hy, hxy⟩ := Set.one_lt_encard_iff.1 (by simpa using hlt)
      rcases lt_or_gt_of_ne hxy with h | h
      exacts [⟨x, y, hx, hy, h⟩, ⟨y, x, hy, hx, h⟩]
    obtain ⟨z, hxz, hzy⟩ := exists_between hxy
    obtain ⟨φ, hφ⟩ := P0050.Source.exists_strictMono_of_mem_jumps hx (sub_one_lt x) hxz
    obtain ⟨ψ, hψ⟩ := P0050.Source.exists_strictMono_of_mem_jumps hy hzy (lt_add_one y)
    obtain ⟨f, hf, hfz, hφ⟩ := hφ 0
    obtain ⟨g, hg, hgz, hψ⟩ := hψ 0
    have hfg : ∀ i j, f i < g j := fun i j => by
      exact_mod_cast (hfz i).2.trans (hgz j).1
    -- The members of `b` at some places near `x` and at some places near `y` are mutually
    -- indiscernible, but neither of the two sequences is indiscernible over `e`.
    have key : ∀ {c : ℕ → ℚ} {χ : L.Formula (Fin N ⊕ Fin l)},
        (∀ j, (χ ∈ P (c (2 * j)) ↔ χ ∈ P (c (2 * j + 1))) ↔ j ≠ 0) →
          ¬ L.IsIndiscernibleSeq (Set.range e) fun k => b (c k) := fun {c χ} hχ hc => by
      refine absurd rfl ((hχ 0).1 ?_)
      have := sameTypeOver_range_iff.1 ((isIndiscernibleSeq_iff_sameTypeOver.1 hc) 1
        (fun _ => 0) (fun _ => 1) (Subsingleton.strictMono _) (Subsingleton.strictMono _))
      have := this (χ.relabel (Sum.map (fun i => ((0 : Fin 1), i)) id))
      rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_map]
        at this
      exact this
    refine (h e he N N _ _ (isIndiscernibleSeq_comp_over hb hf ?_ ?_)
      (isIndiscernibleSeq_comp_over hb hg ?_ ?_)).elim (key hφ) (key hψ)
    exacts [fun _ _ _ => iff_of_true (hfg _ _) (hfg _ _),
      fun _ _ _ => iff_of_false (hfg _ _).not_gt (hfg _ _).not_gt,
      fun _ _ _ => iff_of_false (hfg _ _).not_gt (hfg _ _).not_gt,
      fun _ _ _ => iff_of_true (hfg _ _) (hfg _ _)]

end P0158
