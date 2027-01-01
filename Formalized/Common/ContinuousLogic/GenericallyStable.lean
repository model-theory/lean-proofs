module

public import Formalized.Common.ContinuousLogic.Invariant
public import Formalized.Common.ContinuousLogic.Types
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort

/-!
# Sampling from a generically stable type

Let `p` be a global type that is generically stable over a small set `A`, in a saturated structure
of continuous logic. Let `Φ(x, z)` be a formula. We show that long Morley sequences approximate `p`
uniformly: for every `ε > 0` there is a number `n₀` such that, for every Morley sequence `(a i)` in
`p` over `A`, every set `I` of at least `n₀` indices and every tuple `c`, the average of the values
`Φ(a i, c)` with `i ∈ I` differs from the value of `Φ(x, c)` at `p` by at most `ε`
(`ContinuousLogic.GlobalType.IsGenericallyStable.exists_average`).

It follows that the function `c ↦ Φ(x, c)` at `p` is approximated uniformly by formulas over `A`
(`ContinuousLogic.GlobalType.IsGenericallyStable.exists_definition`).

For the proof we show that the number of indices `i` for which `Φ(a i, c)` is not close to the value
at `p` is bounded, where the bound depends neither on the Morley sequence nor on `c`. Otherwise
there would be, by compactness, Morley sequences `(b i)` and `(e i)` and a tuple `c` such that all
values `Φ(b i, c)` are larger than all values `Φ(e i, c)` by at least `ε`.
-/

public section

open FirstOrder Set Filter Topology Cardinal

universe u v w

namespace ContinuousLogic

namespace GlobalType

variable {L : Language.{u, v}} {N : Type w} [Structure L N] [Nonempty N] {x : Type} [Finite x]
  {κ : Cardinal.{w}} {p : GlobalType L N x} {A : Set N}

omit [Nonempty N] in
/-- If finite Morley sequences of every length are given, then a limit of their types along a
nonprincipal ultrafilter is the type of a Morley sequence. -/
theorem isMorley_of_tendsto (hp : p.IsInvariant A) {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop)
    {b : ℕ → ℕ → x → N} (hb : ∀ l, p.IsMorleyUpTo A l (b l)) {a : ℕ → x → N}
    (h : ∀ φ : Formula L ((ℕ × x) ⊕ A),
      Tendsto (fun l => φ.realize (Sum.elim (fun z : ℕ × x => b l z.1 z.2) (↑))) V
        (𝓝 (φ.realize (Sum.elim (fun z : ℕ × x => a z.1 z.2) (↑))))) :
    p.IsMorley A a := by
  intro i
  refine (hb (i + 1)).of_sameType hp (fun φ => ?_) i i.lt_succ_self
  have h1 := h (φ.relabel (Sum.map (Prod.map Fin.val id) id))
  simp only [Formula.realize_relabel, Sum.elim_comp_map] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [hV (Ici_mem_atTop (i + 1))] with l hl
  exact (hb (i + 1)).sameType hp ((hb l).mono hl) φ

/-- The number of terms of a Morley sequence whose value is too large is bounded. -/
theorem IsGenericallyStable.exists_card_le (hp : p.IsGenericallyStable A) (hN : IsSaturated L κ N)
    (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {ζ : Type} [Finite ζ] (Φ : Formula L (x ⊕ ζ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℕ, ∀ a, p.IsMorley A a → ∀ (c : ζ → N) (E : Finset ℕ),
      (∀ i ∈ E, p.eval Φ c + ε ≤ Φ.realize (Sum.elim (a i) c)) → E.card ≤ K := by
  by_contra! hcon
  choose a ha c E hE hcard using hcon
  choose F hFE hF using fun l => Finset.exists_subset_card_eq (hcard l).le
  -- finite Morley sequences for which all values are too large
  let κ' : ∀ l, Fin l ↪o ℕ := fun l => (F l).orderEmbOfFin (hF l)
  let b : ℕ → ℕ → x → N := fun l i => if h : i < l then a l (κ' l ⟨i, h⟩) else a l 0
  have hb : ∀ l, p.IsMorleyUpTo A l (b l) := by
    intro l i hi
    simp only [b, dite_eq_left hi]
    refine (ha l _).mono (union_subset_union_right _ (iUnion₂_subset fun m hm => ?_))
    rw [dite_eq_left (hm.trans hi)]
    exact subset_iUnion₂_of_subset (κ' l ⟨m, hm.trans hi⟩)
      ((κ' l).strictMono (Fin.mk_lt_mk.2 hm)) subset_rfl
  have hb' : ∀ i l, i < l → p.eval Φ (c l) + ε ≤ Φ.realize (Sum.elim (b l i) (c l)) := by
    intro i l hi
    simp only [b, dite_eq_left hi]
    exact hE l _ (hFE l ((F l).orderEmbOfFin_mem (hF l) _))
  -- Morley sequences over larger sets, for which all values are correct
  have hc : ∀ l, #(A ∪ range (c l) : Set N) < κ := fun l =>
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ hA ((finite_range _).mk_lt_aleph0.trans_le hκ))
  choose e he using fun l => p.exists_isMorley hN hκ (hc l)
  have he' : ∀ l i, Φ.realize (Sum.elim (e l i) (c l)) = p.eval Φ (c l) := fun l i =>
    (he l i).eval_eq Φ fun k => .inl (.inr ⟨k, rfl⟩)
  have he : ∀ l, p.IsMorley A (e l) := fun l i =>
    (he l i).mono (union_subset_union_left _ subset_union_left)
  -- the limit along a nonprincipal ultrafilter
  let V : Ultrafilter ℕ := hyperfilter ℕ
  have hV : (V : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨d, hd⟩ := hN.exists_tendsto V hκ hA fun l =>
    Sum.elim (Sum.elim (fun z : ℕ × x => b l z.1 z.2) fun z : ℕ × x => e l z.1 z.2) (c l)
  let b₁ : ℕ → x → N := fun i k => d (.inl (.inl (i, k)))
  let e₁ : ℕ → x → N := fun i k => d (.inl (.inr (i, k)))
  let c₁ : ζ → N := fun k => d (.inr k)
  have hb₁ : p.IsMorley A b₁ := isMorley_of_tendsto hp.1 hV hb fun φ => by
    have := hd (φ.relabel (Sum.map (.inl ∘ .inl) id))
    simp only [Formula.realize_relabel, Sum.elim_comp_map] at this
    exact this
  have he₁ : p.IsMorley A e₁ := isMorley_of_tendsto hp.1 hV (fun l => (he l).upTo l) fun φ => by
    have := hd (φ.relabel (Sum.map (.inl ∘ .inr) id))
    simp only [Formula.realize_relabel, Sum.elim_comp_map] at this
    exact this
  obtain ⟨r, hr⟩ : ∃ r, Tendsto (fun l => p.eval Φ (c l)) V (𝓝 r) := by
    obtain ⟨C, hC⟩ := Φ.exists_abs_realize_le (N := N)
    exact V.exists_tendsto_of_abs_le fun l => p.abs_eval_le fun a => hC _
  have h1 : ∀ i, r + ε ≤ Φ.realize (Sum.elim (b₁ i) c₁) := by
    intro i
    have := hd (Φ.relabel (Sum.elim (fun k => .inl (.inl (.inl (i, k)))) fun k => .inl (.inr k)))
    simp only [Formula.realize_relabel, Sum.comp_elim] at this
    refine le_of_tendsto_of_tendsto (hr.add_const ε) this ?_
    filter_upwards [hV (Ioi_mem_atTop i)] with l hl
    exact hb' i l hl
  have h2 : ∀ i, Φ.realize (Sum.elim (e₁ i) c₁) = r := by
    intro i
    have := hd (Φ.relabel (Sum.elim (fun k => .inl (.inl (.inr (i, k)))) fun k => .inl (.inr k)))
    simp only [Formula.realize_relabel, Sum.comp_elim] at this
    exact tendsto_nhds_unique this (hr.congr fun l => (he' l i).symm)
  -- this contradicts generic stability
  have h3 := hp.2 b₁ hb₁ (Φ.relabel (Sum.map id c₁))
  have h4 := hp.2 e₁ he₁ (Φ.relabel (Sum.map id c₁))
  simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Function.id_comp]
    at h3 h4
  have h5 := ge_of_tendsto' h3 h1
  have h6 := tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun i => (h2 i).symm)
  linarith

/-- If at most `K` of the numbers `t i ≤ C` are larger than `ε`, then their sum is not large. -/
theorem _root_.Finset.sum_le_of_card_filter_le {I : Finset ℕ} {t : ℕ → ℝ} {C ε : ℝ} {K : ℕ}
    (hC : ∀ i ∈ I, t i ≤ C) (hC0 : 0 ≤ C) (hε : 0 ≤ ε) (hK : (I.filter fun i => ε ≤ t i).card ≤ K) :
    ∑ i ∈ I, t i ≤ I.card * ε + K * C := by
  calc ∑ i ∈ I, t i ≤ ∑ i ∈ I, (ε + if ε ≤ t i then C else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs with h
        · linarith [hC i hi]
        · linarith
    _ = I.card * ε + (I.filter fun i => ε ≤ t i).card * C := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- Long Morley sequences in a generically stable type approximate the type uniformly. -/
theorem IsGenericallyStable.exists_average (hp : p.IsGenericallyStable A) (hN : IsSaturated L κ N)
    (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {ζ : Type} [Finite ζ] (Φ : Formula L (x ⊕ ζ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ a, p.IsMorley A a → ∀ I : Finset ℕ, n₀ ≤ I.card →
      ∀ c : ζ → N, |∑ i ∈ I, Φ.realize (Sum.elim (a i) c) - I.card * p.eval Φ c| ≤ I.card * ε := by
  obtain ⟨K₁, hK₁⟩ := hp.exists_card_le hN hκ hA Φ (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hp.exists_card_le hN hκ hA (.const 0 - Φ) (half_pos hε)
  obtain ⟨C, hC⟩ := Φ.exists_abs_realize_le (N := N)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (((K₁ + K₂ : ℕ) : ℝ) * (2 * C) / (ε / 2))
  refine ⟨n₀ + 1, n₀.succ_pos, fun a ha I hI c => ?_⟩
  have hc := abs_le.1 (p.abs_eval_le (φ := Φ) (c := c) fun a => hC _)
  have hI' : ((K₁ + K₂ : ℕ) : ℝ) * (2 * C) ≤ I.card * (ε / 2) := by
    rw [div_le_iff₀ (half_pos hε)] at hn₀
    refine hn₀.trans (mul_le_mul_of_nonneg_right ?_ (half_pos hε).le)
    exact_mod_cast n₀.le_succ.trans hI
  push_cast at hI'
  have h1 : 0 ≤ (K₁ : ℝ) * (2 * C) := by positivity
  have h2 : 0 ≤ (K₂ : ℝ) * (2 * C) := by positivity
  have key : ∑ i ∈ I, Φ.realize (Sum.elim (a i) c) - I.card * p.eval Φ c =
      ∑ i ∈ I, (Φ.realize (Sum.elim (a i) c) - p.eval Φ c) := by simp
  rw [key, abs_le]
  constructor
  · have := Finset.sum_le_of_card_filter_le (I := I) (C := 2 * C) (K := K₂)
      (t := fun i => p.eval Φ c - Φ.realize (Sum.elim (a i) c))
      (fun i _ => by linarith [(abs_le.1 (hC (Sum.elim (a i) c))).1]) (by positivity)
      (half_pos hε).le (hK₂ a ha c _ fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        simp only [eval_sub, eval_const, Formula.realize_sub, Formula.realize_const]
        linarith)
    have h3 : ∑ i ∈ I, (Φ.realize (Sum.elim (a i) c) - p.eval Φ c) =
        -∑ i ∈ I, (p.eval Φ c - Φ.realize (Sum.elim (a i) c)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => (neg_sub _ _).symm
    rw [h3]
    linarith
  · have := Finset.sum_le_of_card_filter_le (I := I) (C := 2 * C) (K := K₁)
      (t := fun i => Φ.realize (Sum.elim (a i) c) - p.eval Φ c)
      (fun i _ => by linarith [(abs_le.1 (hC (Sum.elim (a i) c))).2]) (by positivity)
      (half_pos hε).le (hK₁ a ha c _ fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        linarith)
    linarith

/-- The values of `Φ(x, c)` at a generically stable type `p` are approximated uniformly in `c` by a
formula with parameters from the set over which `p` is generically stable. -/
theorem IsGenericallyStable.exists_definition (hp : p.IsGenericallyStable A)
    (hN : IsSaturated L κ N) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {ζ : Type} [Finite ζ]
    (Φ : Formula L (x ⊕ ζ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Formula L (ζ ⊕ A), ∀ c, |p.eval Φ c - D.realize (Sum.elim c (↑))| ≤ ε := by
  obtain ⟨n, hn, h⟩ := hp.exists_average hN hκ hA Φ (ε := ε / 5) (by positivity)
  obtain ⟨a, ha⟩ := p.exists_isMorley hN hκ hA
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let G : Formula L (ζ ⊕ (Fin n × x)) := .const (n : ℝ)⁻¹ * .sum fun i : Fin n =>
    Φ.relabel (Sum.elim (fun k => .inr (i, k)) .inl)
  obtain ⟨D, hD⟩ := hN.exists_formula_of_invariant hκ hA (ε := ε / 5) (g := p.eval Φ)
    (fun c c' hc => by
      have := hp.1.eval_eq (Φ.relabel (Sum.map id Sum.inl)) hc
      simpa only [eval_relabel, Sum.elim_comp_inl] using this)
    G (fun z => a z.1 z.2) (by positivity) fun c => by
      have h1 := h a ha (Finset.range n) (by simp) c
      have h2 : G.realize (Sum.elim c fun z => a z.1 z.2) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ.realize (Sum.elim (a i) c) := by
        simp only [G, Formula.realize_mul, Formula.realize_const, Formula.realize_sum,
          Formula.realize_relabel, Sum.comp_elim, Finset.sum_range]
        rfl
      rw [h2, abs_sub_comm]
      rw [Finset.card_range] at h1
      calc |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ.realize (Sum.elim (a i) c) - p.eval Φ c|
          = (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, Φ.realize (Sum.elim (a i) c) - n * p.eval Φ c| := by
            rw [← abs_of_pos (inv_pos.2 hn'), ← abs_mul, abs_of_pos (inv_pos.2 hn')]
            congr 1
            field_simp
        _ ≤ (n : ℝ)⁻¹ * (n * (ε / 5)) := by gcongr
        _ = ε / 5 := by field_simp
  exact ⟨D, fun c => (hD c).trans (by linarith)⟩

end GlobalType

end ContinuousLogic
