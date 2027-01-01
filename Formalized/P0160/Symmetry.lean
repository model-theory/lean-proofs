module

public import Formalized.P0160.Places

/-!
# Shifted tuples: approximation and symmetry

Let `H` be a global height on a countable field `L` with a representation by absolute values
`|·|_w`. We prove two statements on sequences of tuples of elements of `L` that are moved by
embeddings of `L` into itself which preserve the height.

## Main results

* `P0160.ae_exists_near`: let `z₀, z₁, …` be tuples such that, for all `j` and `n`, some embedding
  fixes `c` and maps `z_l` to `z_{j+l}` for `l ≤ n`. Then for almost every `w` with `|c|_w ≠ 1` the
  numbers `log |z₀|_w` are approximated by the numbers `log |z_l|_w` with `l ≥ 1`. This is the
  argument of Lemma 4.5 of the paper on P0160.
* `P0160.cone_symmetric`: let `(d_i)` be tuples with indices of two kinds, such that the joint law
  of `d_i` and `d_j` does not depend on `i ≠ j` and the joint law of `c` and `d_i` depends only on
  the kind of `i`. Then it does not depend on the kind either. This is the argument with the Hilbert
  space in Section 6 of the paper, here for all measurable functions.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw
open scoped ENNReal

universe w

namespace P0160

variable {e : ℝ} {L : Type w} [Field L] [Countable L] {H : GVFHeight e L} (R : H.Repr)

/-- The integral of a homogeneous function of the logarithms of the absolute values of a tuple does
not change under an embedding that preserves the height. -/
theorem integral_law {τ : L →+* L} (hτ : Preserves H τ) {ι : Type*} [Finite ι] (z : ι → L)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Measurable Φ) (hhom : IsHomogeneous Φ)
    (h1 : Integrable (fun w => Φ fun i => lg R w (τ (z i))) R.ν)
    (h2 : Integrable (fun w => Φ fun i => lg R w (z i)) R.ν) :
    ∫ w, Φ (fun i => lg R w (τ (z i))) ∂R.ν = ∫ w, Φ (fun i => lg R w (z i)) ∂R.ν := by
  have := sigmaFinite R
  exact integral_eq_of_cone_eq (Measurable.of_eval fun i => measurable_lg R _)
    (Measurable.of_eval fun i => measurable_lg R _) hΦ hhom h1 h2 fun A hA h0 => law R hτ z hA h0

theorem measurable_prop_lt {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x < g x :=
  measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem measurable_prop_le {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x ≤ g x :=
  measurableSet_setOfPred.1 (measurableSet_le hf hg)

/-- **Approximation by shifts.** Let `z₀, z₁, …` be tuples of elements such that for all `j` and `n`
there is an embedding of the field that preserves the height, fixes `c` and maps `z_l` to `z_{j+l}`
for `l ≤ n`. Then for almost every place `w` with `|c|_w ≠ 1` and every `ε > 0` there is `l ≥ 1`
such that `log |z₀|_w` and `log |z_l|_w` differ by less than `ε`. -/
theorem ae_exists_near (c : L) {ι : Type*} [Finite ι] (z : ℕ → ι → L)
    (hz : ∀ j n : ℕ, ∃ τ : L →+* L, Preserves H τ ∧ τ c = c ∧
      ∀ l ≤ n, ∀ i, τ (z l i) = z (j + l) i) :
    ∀ᵐ w ∂R.ν, lg R w c ≠ 0 →
      ∀ ε > 0, ∃ l, ∀ i, |lg R w (z (l + 1) i) - lg R w (z 0 i)| < ε := by
  classical
  have := sigmaFinite R
  have := Fintype.ofFinite ι
  -- the events
  let E (q : ℚ × (ι → ℚ) × (ι → ℚ)) (j : ℕ) : Set (R.Ω × ℝ) :=
    {p | (q.1 : ℝ) ≤ |ell R p c| ∧ ∀ i, q.2.1 i < ell R p (z j i) ∧ ell R p (z j i) < q.2.2 i}
  have hE (q) (j) : MeasurableSet (E q j) :=
    measurableSet_setOfPred.2 ((measurable_prop_le measurable_const (measurable_ell R c).norm).and
      (Measurable.forall fun i => (measurable_prop_lt measurable_const (measurable_ell R _)).and
        (measurable_prop_lt (measurable_ell R _) measurable_const)))
  -- almost every point of the first event belongs to a later one
  have key (q : ℚ × (ι → ℚ) × (ι → ℚ)) (hq : 0 < q.1) :
      cone R.ν (E q 0 \ ⋃ l, E q (l + 1)) = 0 := by
    refine measure_diff_iUnion_eq_zero (T := {p | (q.1 : ℝ) ≤ |ell R p c|}) (hE q)
      (cone_setOf_le_abs_div_ne_top (measurable_lg R c) (integrable_lg R c) (by exact_mod_cast hq))
      (fun j p hp => hp.1) fun j n => ?_
    obtain ⟨τ, hτ, hc, hτz⟩ := hz j n
    -- the tuple of all elements that occur, and the set of vectors
    let y : Option (Fin (n + 1) × ι) → L := fun o => o.elim c fun i => z i.1 i.2
    let box (v : Option (Fin (n + 1) × ι) → ℝ) (l : Fin (n + 1)) : Prop :=
      ∀ i, q.2.1 i < v (some (l, i)) ∧ v (some (l, i)) < q.2.2 i
    let A : Set (Option (Fin (n + 1) × ι) → ℝ) :=
      {v | (q.1 : ℝ) ≤ |v none| ∧ box v 0 ∧ ∀ l : Fin (n + 1), l ≠ 0 → ¬ box v l}
    have hbox (l) : Measurable fun v => box v l := Measurable.forall fun i =>
      (measurable_prop_lt measurable_const (measurable_pi_apply _)).and
        (measurable_prop_lt (measurable_pi_apply _) measurable_const)
    have hA : MeasurableSet A :=
      measurableSet_setOfPred.2
        ((measurable_prop_le measurable_const (measurable_pi_apply _).norm).and
          ((hbox 0).and (Measurable.forall fun l => measurable_const.imp (hbox l).not)))
    have h0 : (0 : Option (Fin (n + 1) × ι) → ℝ) ∉ A := fun h => by
      have h1 := h.1
      rw [Pi.zero_apply, abs_zero] at h1
      exact absurd h1 (not_le.2 (by exact_mod_cast hq))
    have h1 := law R hτ y hA h0
    have h2 (k : ℕ) (x : Option (Fin (n + 1) × ι) → L) (hx : x none = c)
        (hx' : ∀ (l : Fin (n + 1)) i, x (some (l, i)) = z (k + l) i) :
        {p | (fun i => ell R p (x i)) ∈ A} = E q k \ ⋃ l ∈ Finset.Icc 1 n, E q (k + l) := by
      ext p
      have h3 (l : Fin (n + 1)) : box (fun i => ell R p (x i)) l ↔
          ∀ i, q.2.1 i < ell R p (z (k + l) i) ∧ ell R p (z (k + l) i) < q.2.2 i := by
        simp only [box, hx']
      simp only [A, E, mem_ofPred_eq, mem_sdiff, mem_iUnion, h3, hx, not_exists, exists_prop,
        not_and, Finset.mem_Icc, Fin.val_zero, add_zero]
      constructor
      · rintro ⟨h4, h5, h6⟩
        refine ⟨⟨h4, h5⟩, fun l hl _ => h6 ⟨l, by lia⟩ fun h => ?_⟩
        have := congrArg Fin.val h
        simp at this
        lia
      · rintro ⟨⟨h4, h5⟩, h6⟩
        refine ⟨h4, h5, fun l hl => h6 l ⟨Nat.one_le_iff_ne_zero.2 fun h => hl (Fin.ext h), by lia⟩
          h4⟩
    rw [h2 j (fun o => τ (y o)) hc fun l i => hτz l (by lia) i,
      h2 0 y rfl fun l i => by rw [zero_add]; rfl] at h1
    simpa only [zero_add] using h1
  have hall : ∀ᵐ p ∂cone R.ν, ∀ q : ℚ × (ι → ℚ) × (ι → ℚ), 0 < q.1 → p ∈ E q 0 →
      ∃ l, p ∈ E q (l + 1) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < q.1
    · refine (measure_eq_zero_iff_ae_notMem.1 (key q hq)).mono fun p hp _ h => ?_
      by_contra! h1
      exact hp ⟨h, by simpa using h1⟩
    · exact .of_forall fun p h => absurd h hq
  refine ae_of_ae_cone (((ae_cone_pos R.ν).and hall).mono fun p ⟨hp, h⟩ hc ε hε => ?_)
  have hell (d : L) : lg R p.1 d = p.2 * ell R p d := (mul_div_cancel₀ _ hp.ne').symm
  have hc' : 0 < |ell R p c| := abs_pos.2 (div_ne_zero hc hp.ne')
  obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn hc'
  have hε' : 0 < ε / (2 * p.2) := by positivity
  choose a ha ha' using fun i => exists_rat_btwn (sub_lt_self (ell R p (z 0 i)) hε')
  choose b hb hb' using fun i => exists_rat_btwn (lt_add_of_pos_right (ell R p (z 0 i)) hε')
  obtain ⟨l, -, hl⟩ := h (δ, a, b) (by exact_mod_cast hδ) ⟨hδ'.le, fun i => ⟨ha' i, hb i⟩⟩
  refine ⟨l, fun i => ?_⟩
  rw [hell, hell, ← mul_sub, abs_mul, abs_of_pos hp, ← lt_div_iff₀' hp, abs_lt]
  have h1 : ε / p.2 = ε / (2 * p.2) + ε / (2 * p.2) := by
    field_simp
    ring
  have h2 := hl i
  have h3 := ha i
  have h4 := hb' i
  constructor <;> linarith

/-- The vectors with a coordinate of absolute value at least `1 / (n + 1)`. -/
def awayFromZero (ι : Type*) (n : ℕ) : Set (ι → ℝ) := {v | ∃ i, 1 / ((n : ℝ) + 1) ≤ |v i|}

theorem measurableSet_awayFromZero (ι : Type*) [Countable ι] (n : ℕ) :
    MeasurableSet (awayFromZero ι n) :=
  measurableSet_setOfPred.2 (Measurable.exists fun i =>
    measurable_prop_le measurable_const (measurable_pi_apply i).norm)

theorem monotone_awayFromZero (ι : Type*) : Monotone (awayFromZero ι) := fun n k h _ ⟨i, hi⟩ =>
  ⟨i, (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hi⟩

theorem iUnion_awayFromZero (ι : Type*) : ⋃ n, awayFromZero ι n = {0}ᶜ := by
  ext v
  simp only [awayFromZero, mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨n, i, h⟩ rfl
    rw [Pi.zero_apply, abs_zero] at h
    exact absurd h (not_le.2 (by positivity))
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hi)
    exact ⟨n, i, hn.le⟩

theorem cone_awayFromZero_ne_top {ι : Type*} [Finite ι] (z : ι → L) (n : ℕ) :
    cone R.ν {p | (fun i => ell R p (z i)) ∈ awayFromZero ι n} ≠ ∞ := by
  have := sigmaFinite R
  have := Fintype.ofFinite ι
  have h1 : {p | (fun i => ell R p (z i)) ∈ awayFromZero ι n} =
      ⋃ i, {p | 1 / ((n : ℝ) + 1) ≤ |ell R p (z i)|} := by
    ext p
    simp [awayFromZero]
  rw [h1]
  refine ne_top_of_le_ne_top ?_ (measure_iUnion_fintype_le _ _)
  exact ENNReal.sum_ne_top.2 fun i _ => cone_setOf_le_abs_div_ne_top (measurable_lg R _)
    (integrable_lg R _) (by positivity)

omit [Countable L] in
theorem measurable_ell_tuple {ι : Type*} (z : ι → L) :
    Measurable fun (p : R.Ω × ℝ) (i : ι) => ell R p (z i) :=
  Measurable.of_eval fun _ => measurable_ell R _

/-- **The symmetry of joint laws.** Let `c` be a tuple of elements, and let `(d_i)` be a family of
tuples whose indices `i = (n, t)` are of two kinds. Suppose that embeddings that preserve the height
move every `d_i` to every other one and every pair `(d_i, d_j)` with `i ≠ j` to a fixed pair, in one
of the two orders, and that embeddings that also fix `c` move `d_i` to `d_j` if `i` and `j` are of
the same kind. Then the joint law of `c` and `d_i` is the same for both kinds of indices. -/
theorem cone_symmetric {ι κ : Type*} [Finite ι] [Finite κ] (c : ι → L) (d : ℕ × Bool → κ → L)
    (h1 : ∀ i, ∃ τ : L →+* L, Preserves H τ ∧ ∀ k, τ (d (0, true) k) = d i k)
    (h2 : ∀ i j, i ≠ j → ∃ τ : L →+* L, Preserves H τ ∧
      ((∀ k, τ (d (0, true) k) = d i k) ∧ (∀ k, τ (d (1, true) k) = d j k) ∨
        (∀ k, τ (d (0, true) k) = d j k) ∧ ∀ k, τ (d (1, true) k) = d i k))
    (h3 : ∀ n t, ∃ τ : L →+* L, Preserves H τ ∧ (∀ i, τ (c i) = c i) ∧
      ∀ k, τ (d (0, t) k) = d (n, t) k)
    {Z : Set ((ι → ℝ) × (κ → ℝ))} (hZ : MeasurableSet Z) (h0 : (0, 0) ∉ Z) :
    cone R.ν {p | ((fun i => ell R p (c i)), fun k => ell R p (d (0, true) k)) ∈ Z} =
      cone R.ν {p | ((fun i => ell R p (c i)), fun k => ell R p (d (0, false) k)) ∈ Z} := by
  have := sigmaFinite R
  have h0U (ι : Type _) (n : ℕ) : (0 : ι → ℝ) ∉ awayFromZero ι n := fun h => by
    have := mem_iUnion_of_mem n h
    rw [iUnion_awayFromZero] at this
    exact this rfl
  refine measure_preimage_prodMk_eq (m := cone R.ν) (C := fun p i => ell R p (c i))
    (D := fun p k => ell R p (d (0, true) k)) (D' := fun p k => ell R p (d (0, false) k))
    (measurable_ell_tuple R c) (measurable_ell_tuple R _) (measurable_ell_tuple R _)
    (measurableSet_awayFromZero ι) (measurableSet_awayFromZero κ) (monotone_awayFromZero κ)
    (iUnion_awayFromZero ι) (iUnion_awayFromZero κ) (cone_awayFromZero_ne_top R c)
    (cone_awayFromZero_ne_top R _) (fun B hB hB0 => ?_) (fun A B n k hA hB hAU hBV => ?_) hZ h0
  · obtain ⟨τ, hτ, hτd⟩ := h1 (0, false)
    have := law R hτ (d (0, true)) hB hB0
    simp only [hτd] at this
    exact this.symm
  · have hB0 : 0 ∉ B := fun h => h0U _ k (hBV h)
    let A' : Set (R.Ω × ℝ) := {p | (fun i => ell R p (c i)) ∈ A}
    let B' (i : ℕ × Bool) : Set (R.Ω × ℝ) := {p | (fun k => ell R p (d i k)) ∈ B}
    have hA' : MeasurableSet A' := measurable_ell_tuple R c hA
    have hB' (i) : MeasurableSet (B' i) := measurable_ell_tuple R (d i) hB
    have hAfin : cone R.ν A' ≠ ∞ :=
      ne_top_of_le_ne_top (cone_awayFromZero_ne_top R c n) (measure_mono fun p hp => hAU hp)
    have hBfin (i) : cone R.ν (B' i) ≠ ∞ :=
      ne_top_of_le_ne_top (cone_awayFromZero_ne_top R (d i) k) (measure_mono fun p hp => hBV hp)
    have h4 (i) : cone R.ν (B' i) = cone R.ν (B' (0, true)) := by
      obtain ⟨τ, hτ, hτd⟩ := h1 i
      have := law R hτ (d (0, true)) hB hB0
      simp only [hτd] at this
      exact this
    have h5 (i j) (hij : i ≠ j) :
        cone R.ν (B' i ∩ B' j) = cone R.ν (B' (0, true) ∩ B' (1, true)) := by
      obtain ⟨τ, hτ, hτd⟩ := h2 i j hij
      have h6 := law R hτ (Sum.elim (d (0, true)) (d (1, true)))
        (A := {v | (fun k => v (.inl k)) ∈ B ∧ (fun k => v (.inr k)) ∈ B})
        ((Measurable.of_eval (fun k => measurable_pi_apply _) hB).inter
          (Measurable.of_eval (fun k => measurable_pi_apply _) hB)) fun h => hB0 h.1
      simp only [Sum.elim_inl, Sum.elim_inr, mem_ofPred_eq] at h6
      obtain ⟨h7, h8⟩ | ⟨h7, h8⟩ := hτd
      · simp only [h7, h8] at h6
        exact h6
      · simp only [h7, h8] at h6
        rw [inter_comm]
        exact h6
    have h6 (n t) : cone R.ν (A' ∩ B' (n, t)) = cone R.ν (A' ∩ B' (0, t)) := by
      obtain ⟨τ, hτ, hτc, hτd⟩ := h3 n t
      have h7 := law R hτ (Sum.elim c (d (0, t)))
        (A := {v | (fun i => v (.inl i)) ∈ A ∧ (fun k => v (.inr k)) ∈ B})
        ((Measurable.of_eval (fun k => measurable_pi_apply _) hA).inter
          (Measurable.of_eval (fun k => measurable_pi_apply _) hB)) fun h => hB0 h.2
      simp only [Sum.elim_inl, Sum.elim_inr, mem_ofPred_eq, hτc, hτd] at h7
      exact h7
    have h7 := measureReal_inter_eq_of_exchangeable (m := cone R.ν) hA' hB' hAfin hBfin
      (fun i => congrArg ENNReal.toReal (h4 i))
      (fun i j hij => congrArg ENNReal.toReal (h5 i j hij))
      (fun n => congrArg ENNReal.toReal (h6 n true))
      (fun n => congrArg ENNReal.toReal (h6 n false))
    have h8 (t) : cone R.ν (A' ∩ B' (0, t)) ≠ ∞ :=
      ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
    exact (ENNReal.toReal_eq_toReal_iff' (h8 true) (h8 false)).1 h7

/-- The symmetry of joint laws for the integrals of homogeneous functions. -/
theorem integral_symmetric {ι κ : Type*} [Finite ι] [Finite κ] (c : ι → L) (d : ℕ × Bool → κ → L)
    (h1 : ∀ i, ∃ τ : L →+* L, Preserves H τ ∧ ∀ k, τ (d (0, true) k) = d i k)
    (h2 : ∀ i j, i ≠ j → ∃ τ : L →+* L, Preserves H τ ∧
      ((∀ k, τ (d (0, true) k) = d i k) ∧ (∀ k, τ (d (1, true) k) = d j k) ∨
        (∀ k, τ (d (0, true) k) = d j k) ∧ ∀ k, τ (d (1, true) k) = d i k))
    (h3 : ∀ n t, ∃ τ : L →+* L, Preserves H τ ∧ (∀ i, τ (c i) = c i) ∧
      ∀ k, τ (d (0, t) k) = d (n, t) k)
    {Φ : (ι ⊕ κ → ℝ) → ℝ} (hΦ : Measurable Φ) (hhom : IsHomogeneous Φ)
    (hint : ∀ t, Integrable (fun w => Φ fun i => lg R w (Sum.elim c (d (0, t)) i)) R.ν) :
    ∫ w, Φ (fun i => lg R w (Sum.elim c (d (0, true)) i)) ∂R.ν =
      ∫ w, Φ (fun i => lg R w (Sum.elim c (d (0, false)) i)) ∂R.ν := by
  have := sigmaFinite R
  refine integral_eq_of_cone_eq (Measurable.of_eval fun i => measurable_lg R _)
    (Measurable.of_eval fun i => measurable_lg R _) hΦ hhom (hint true) (hint false)
    fun A hA h0 => ?_
  have hf : Measurable fun (v : (ι → ℝ) × (κ → ℝ)) (i : ι ⊕ κ) => Sum.elim v.1 v.2 i :=
    Measurable.of_eval fun i => by
      cases i
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_pi_apply _).comp measurable_snd
  have hf0 : (0 : ι ⊕ κ → ℝ) = fun i => Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) i :=
    funext fun i => by cases i <;> rfl
  have h4 := cone_symmetric R c d h1 h2 h3 (hf hA) fun h => h0 (by rw [hf0]; exact h)
  have h5 (t : Bool) : {p | (fun i => lg R p.1 (Sum.elim c (d (0, t)) i) / p.2) ∈ A} =
      {p | ((fun i => ell R p (c i)), fun k => ell R p (d (0, t) k)) ∈
        (fun (v : (ι → ℝ) × (κ → ℝ)) (i : ι ⊕ κ) => Sum.elim v.1 v.2 i) ⁻¹' A} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage]
    rw [show (fun i => lg R p.1 (Sum.elim c (d (0, t)) i) / p.2) = fun i =>
      Sum.elim (fun i => ell R p (c i)) (fun k => ell R p (d (0, t) k)) i from
        funext fun i => by cases i <;> rfl]
  rw [h5, h5]
  exact h4

end P0160
