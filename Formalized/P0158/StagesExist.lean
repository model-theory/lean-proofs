module

public import Formalized.P0158.Stage
public import Formalized.P0158.Stages
public import Formalized.P0158.Frame
public import Formalized.P0158.Pair
public import Mathlib.SetTheory.Cardinal.Order

/-!
# A sequence of random pairs with witnesses exists if the bound is false

Let `φ(w; x)` be a formula and `p(w)` a partial type in a structure `𝕄` in which no formula has
the independence property. Suppose that for some `ξ` with `0 < ξ < 1` there are no finite part
`p₀` of `p` and no constant `C'` such that `|T| ≤ C' * |S| ^ (1 / ξ)` for all finite sets `S` of
points and all finite sets `T` of realizations of `p₀` with different traces on `S`. Then there is
a sequence `P0158.Stages p φ lam C` (`P0158.exists_stages`).

* `P0158.exists_many_pairs`: the step from many traces to many pairs in `P0158.members`.
* `P0158.exists_stageData`: one member of the sequence, for given finitely many formulas.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Finset FiniteEntropy

namespace P0158

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}
  {φ : L.Formula (Fin l ⊕ Fin m)}

/-- **From many traces to many pairs.** -/
theorem exists_many_pairs [LinearOrder (Fin m → 𝕄)]
    (hNIP : ∃ n, ¬ φ.HasIndependencePropertyAt 𝕄 n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (p₀ : Finset (L.Formula (Fin l)))
    (hfail : ∀ C' : ℝ, ∃ (S : Finset (Fin m → 𝕄)) (Tt : Finset (Fin l → 𝕄)), S.Nonempty ∧
      (∀ w ∈ Tt, ∀ ψ ∈ p₀, ψ.Realize w) ∧
      (∀ w ∈ Tt, ∀ w' ∈ Tt, (∀ a ∈ S, φ.Realize (Sum.elim w a) ↔ φ.Realize (Sum.elim w' a)) →
        w = w') ∧ C' * (S.card : ℝ) ^ (1 / ξ) < Tt.card)
    {J : ℝ} (hJ : 0 ≤ J) :
    ∃ (S : Finset (Fin m → 𝕄)) (T : Finset {w : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize w}),
      J * (S.card : ℝ) ^ (2 - ξ) < cnt (fun (a : Fin m → 𝕄)
        (w : {w : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize w}) => φ.Realize (Sum.elim w.1 a)) 2 S T := by
  classical
  by_contra hcon
  obtain ⟨n, hn⟩ := hNIP
  obtain ⟨C', hC'⟩ := exists_card_le_rpow (R := fun (a : Fin m → 𝕄)
      (w : {w : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize w}) => φ.Realize (Sum.elim w.1 a))
    hξ0 hξ1 hJ n (fun B hB => by
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hbB, hbinj⟩ : ∃ b : Fin n → Fin m → 𝕄, (∀ i, b i ∈ B) ∧
          Function.Injective b :=
        ⟨fun i => (B.equivFin.symm ⟨i.1, i.2.trans hlt⟩).1,
          fun i => (B.equivFin.symm ⟨i.1, i.2.trans hlt⟩).2, fun i i' he => by
            have := B.equivFin.symm.injective (Subtype.ext he)
            exact Fin.ext (by simpa using this)⟩
      refine hn ⟨b, fun I => ?_⟩
      obtain ⟨w, hw⟩ := hB ((univ.filter fun i : Fin n => i ∈ I).image b) (fun a ha => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 ha
        exact hbB i)
      refine ⟨w.1, fun i => ?_⟩
      rw [hw _ (hbB i), mem_image]
      constructor
      · rintro ⟨i', hi', he⟩
        rw [← hbinj he]
        exact (mem_filter.1 hi').2
      · exact fun hi => ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩)
    (fun S T _ => not_lt.1 fun h => hcon ⟨S, T, h⟩)
  obtain ⟨S, Tt, hS, hTp, hTd, hlt⟩ := hfail C'
  have h := hC' S (Tt.subtype fun w => ∀ ψ ∈ p₀, ψ.Realize w) hS (by
    intro w hw w' hw' hiff
    rw [mem_subtype] at hw hw'
    exact Subtype.ext (hTd _ hw _ hw' hiff))
  rw [card_subtype, filter_true_of_mem hTp] at h
  linarith

/-- The tests of one sort: the traces on the finite set `T` of the sets that are defined by the
instances of the formula `θ(w; v)`. -/
def TestSort {k : ℕ} (θ : L.Formula (Fin l ⊕ Fin k)) {Y : Type*} (T : Finset Y)
    (val : Y → Fin l → 𝕄) : Type _ :=
  {A : Finset T // ∃ b : Fin k → 𝕄, ∀ w : T, w ∈ A ↔ θ.Realize (Sum.elim (val w.1) b)}

noncomputable instance {k : ℕ} (θ : L.Formula (Fin l ⊕ Fin k)) {Y : Type*} (T : Finset Y)
    (val : Y → Fin l → 𝕄) : Fintype (TestSort θ T val) := by
  classical
  exact Subtype.fintype _

open Classical in
/-- The test of a tuple `b`. -/
noncomputable def TestSort.mk {k : ℕ} (θ : L.Formula (Fin l ⊕ Fin k)) {Y : Type*} (T : Finset Y)
    (val : Y → Fin l → 𝕄) (b : Fin k → 𝕄) : TestSort θ T val :=
  ⟨univ.filter fun w : T => θ.Realize (Sum.elim (val w.1) b), b, fun w => by simp⟩

theorem TestSort.mem_mk {k : ℕ} (θ : L.Formula (Fin l ⊕ Fin k)) {Y : Type*} (T : Finset Y)
    (val : Y → Fin l → 𝕄) (b : Fin k → 𝕄) (w : T) :
    w ∈ (TestSort.mk θ T val b).1 ↔ θ.Realize (Sum.elim (val w.1) b) := by
  simp [TestSort.mk]

/-- **One member of the sequence.** -/
theorem exists_stageData [Nonempty 𝕄]
    (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {ξ lam C : ℝ} (hξ0 : 0 < ξ) (hξlam : ξ < lam) (hlam1 : lam < 1) (hC : 0 ≤ C)
    (hlamC : lam ≤ C * (1 - ξ)) (p₀ : Finset (L.Formula (Fin l)))
    (hfail : ∀ C' : ℝ, ∃ (S : Finset (Fin m → 𝕄)) (Tt : Finset (Fin l → 𝕄)), S.Nonempty ∧
      (∀ w ∈ Tt, ∀ ψ ∈ p₀, ψ.Realize w) ∧
      (∀ w ∈ Tt, ∀ w' ∈ Tt, (∀ a ∈ S, φ.Realize (Sum.elim w a) ↔ φ.Realize (Sum.elim w' a)) →
        w = w') ∧ C' * (S.card : ℝ) ^ (1 / ξ) < Tt.card)
    (j : ℕ) (te : ℕ → Σ k, L.Formula (Fin l ⊕ Fin k)) :
    ∃ (Ω : Type (max u v)) (_ : Fintype Ω) (P : Ω → ℝ) (X Y : Ω → Fin m → 𝕄)
      (Z : Ω → Bool × Bool → Fin l → 𝕄),
      (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1 ∧ (∀ ω s, ∀ ψ ∈ p₀, ψ.Realize (Z ω s)) ∧
      (∀ ω s, φ.Realize (Sum.elim (Z ω s) (X ω)) ↔ s.1 = true) ∧
      (∀ ω s, φ.Realize (Sum.elim (Z ω s) (Y ω)) ↔ s.2 = true) ∧
      (∀ i ≤ j, ∀ b : Fin (te i).1 → 𝕄, cprob P (fun ω => ∃ s s',
        ¬ ((te i).2.Realize (Sum.elim (Z ω s) b) ↔ (te i).2.Realize (Sum.elim (Z ω s') b))) ≤
          17 / ((j : ℝ) + 1)) ∧
      ∀ (Ω' : Type (max u v)) [Fintype Ω'] (P' : Ω' → ℝ), (∀ ω, 0 ≤ P' ω) → ∑ ω, P' ω = 1 →
        ∀ W : Ω' → Ω, (∀ ω, pmf P' W ω = P ω) → ∀ (κ : Type (max u v)) (J : Ω' → κ),
          mi P' J (fun ω => Y (W ω)) ≤ lam * mi P' J (fun ω => X (W ω)) +
            (1 + C) * cmi P' J (fun ω => Y (W ω)) (fun ω => X (W ω)) := by
  classical
  let _ : LinearOrder (Fin m → 𝕄) := linearOrderOfSTO WellOrderingRel
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hεdef ▸ by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one hj0]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- the families of the tests have bounded VC-dimension
  have hχ : ∀ i : Fin (j + 1), ∃ d : ℕ, 1 ≤ d ∧
      P0153.VCDimLE (fun (ww : (Fin l → 𝕄) × (Fin l → 𝕄)) (b : Fin (te i).1 → 𝕄) =>
        ¬ ((te i).2.Realize (Sum.elim ww.1 b) ↔ (te i).2.Realize (Sum.elim ww.2 b))) d := by
    intro i
    obtain ⟨χ, hχ⟩ : ∃ χ : L.Formula ((Fin l ⊕ Fin l) ⊕ Fin (te i).1),
        ∀ (w w' : Fin l → 𝕄) (b : Fin (te i).1 → 𝕄), χ.Realize (Sum.elim (Sum.elim w w') b) ↔
          ¬ ((te i).2.Realize (Sum.elim w b) ↔ (te i).2.Realize (Sum.elim w' b)) := by
      refine ⟨(((te i).2.relabel (Sum.map Sum.inl id)).iff
        ((te i).2.relabel (Sum.map Sum.inr id))).not, fun w w' b => ?_⟩
      have e1 : Sum.elim (Sum.elim w w') b ∘ Sum.map Sum.inl id = Sum.elim w b := by
        funext x
        rcases x with x | x <;> rfl
      have e2 : Sum.elim (Sum.elim w w') b ∘ Sum.map Sum.inr id = Sum.elim w' b := by
        funext x
        rcases x with x | x <;> rfl
      rw [Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
        Formula.realize_relabel, e1, e2]
    obtain ⟨n, hn⟩ := hNIP _ _ χ
    refine ⟨max n 1, le_max_right _ _, fun y hy =>
      (vcDimLE_of_not_hasIndependencePropertyAt hn).mono (le_max_left n 1) y fun s => ?_⟩
    obtain ⟨ww, h⟩ := hy s
    exact ⟨Sum.elim ww.1 ww.2, fun i' => (hχ _ _ _).trans (h i')⟩
  choose d hd1 hdvc using hχ
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ∑ i : Fin (j + 1),
      Nat.floor ((2 * (d i : ℝ) / ε) * Real.log (11 / ε)) := ⟨_, rfl⟩
  -- the number of pairs that is needed
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (lam + 1 + C) * Real.log 3 / ε + Real.log 2 +
      C * Real.log (2 * ((4 * 2 ^ n₀ : ℕ) : ℝ)) + Real.log ((4 * 2 ^ n₀ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hk1 : (1 : ℝ) ≤ ((4 * 2 ^ n₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA0 : 0 ≤ A := by
    rw [hA]
    have h1 : 0 ≤ (lam + 1 + C) * Real.log 3 / ε :=
      div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))) hε0.le
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ C * Real.log (2 * ((4 * 2 ^ n₀ : ℕ) : ℝ)) :=
      mul_nonneg hC (Real.log_nonneg (by linarith))
    have h4 : 0 ≤ Real.log ((4 * 2 ^ n₀ : ℕ) : ℝ) := Real.log_nonneg hk1
    linarith
  have hlamξ : 0 < lam - ξ := by linarith
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J = Real.exp (ξ * A / (lam - ξ)) := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by
    rw [hJdef]
    exact Real.one_le_exp (by positivity)
  have hJ : A ≤ (lam - ξ) * (Real.log J / ξ) := by
    rw [hJdef, Real.log_exp]
    have : (lam - ξ) * (ξ * A / (lam - ξ) / ξ) = A := by
      field_simp
    rw [this]
  rw [hA] at hJ
  obtain ⟨S, T, hcnt⟩ := exists_many_pairs (hNIP (Fin l) (Fin m) φ) hξ0 (hξlam.trans hlam1) p₀
    hfail (J := J) (by linarith)
  -- the tests
  have hrep : ∀ (i : Fin (j + 1)) (τ : TestSort (te i).2 T Subtype.val),
      ∃ b : Fin (te i).1 → 𝕄, ∀ w : T, w ∈ τ.1 ↔ (te i).2.Realize (Sum.elim w.1.1 b) :=
    fun i τ => τ.2
  choose rep hrep using hrep
  have hnet_i := fun i : Fin (j + 1) =>
    exists_net_of_vcDimLE (W := T)
      (fun (τ : TestSort (te i).2 T Subtype.val) (w : T) => w ∈ τ.1) (hd1 i)
      (fun y hy => hdvc i (fun x => rep i (y x)) fun s => by
        obtain ⟨ww, h⟩ := hy s
        exact ⟨(ww.1.1.1, ww.2.1.1), fun x =>
          (not_congr (iff_congr (hrep i (y x) ww.1).symm (hrep i (y x) ww.2).symm)).trans
            (h x)⟩) hε0 hε1
  have hnet := exists_net_sigma (W := T) (Ts := fun i : Fin (j + 1) =>
      TestSort (te i).2 T Subtype.val) (fun i τ w => w ∈ τ.1)
    (fun i => Nat.floor ((2 * (d i : ℝ) / ε) * Real.log (11 / ε))) hnet_i
  rw [← hn₀] at hnet
  have : Nonempty (Σ i : Fin (j + 1), TestSort (te i).2 T Subtype.val) :=
    ⟨⟨0, TestSort.mk _ T Subtype.val fun _ => Classical.arbitrary 𝕄⟩⟩
  obtain ⟨G, q, hGne, hGS, hq, hq1, hmax, Zs, π, hπ, hπ1, hwit, hfailP⟩ := exists_stage hξ0
    hξlam hlam1 hC hlamC hε0.le hε0 hJ1 hJ S T hcnt
    (fun (τ : Σ i : Fin (j + 1), TestSort (te i).2 T Subtype.val) (w : T) => w ∈ τ.2.1) hnet
  have hπ1' : ∑ Z : Zs, π Z.1 = 1 := by
    rw [← hπ1]
    exact Finset.sum_coe_sort Zs π
  refine ⟨(G × Zs : Type (max u v)), inferInstance, fun ω => q ω.1 * π ω.2.1,
    fun ω => ω.1.1.1, fun ω => ω.1.1.2, fun ω s => ((ω.2.1 ω.1 s).1).1,
    fun ω => mul_nonneg (hq _) (hπ _ ω.2.2), ?_, fun ω s => ((ω.2.1 ω.1 s).1).2,
    fun ω s => (hwit ω.2.1 ω.2.2 ω.1 s).1, fun ω s => (hwit ω.2.1 ω.2.2 ω.1 s).2, ?_, ?_⟩
  · calc ∑ ω : G × Zs, q ω.1 * π ω.2.1 = ∑ g : G, ∑ Z : Zs, q g * π Z.1 :=
        Fintype.sum_prod_type _
      _ = ∑ g : G, q g := sum_congr rfl fun g _ => by rw [← mul_sum, hπ1', mul_one]
      _ = 1 := hq1
  · intro i hi b
    have hf := hfailP ⟨⟨i, Nat.lt_succ_of_le hi⟩, TestSort.mk (te i).2 T Subtype.val b⟩
    have hE : cprob (fun ω : G × Zs => q ω.1 * π ω.2.1) (fun ω => ∃ s s',
        ¬ ((te i).2.Realize (Sum.elim ((ω.2.1 ω.1 s).1).1 b) ↔
          (te i).2.Realize (Sum.elim ((ω.2.1 ω.1 s').1).1 b))) =
        ∑ Z ∈ Zs, π Z * failProb
          (fun (τ : Σ i : Fin (j + 1), TestSort (te i).2 T Subtype.val) (w : T) => w ∈ τ.2.1)
          q Z ⟨⟨i, Nat.lt_succ_of_le hi⟩, TestSort.mk (te i).2 T Subtype.val b⟩ := by
      rw [cprob_eq_prob]
      unfold prob
      rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_coe_sort Zs]
      refine sum_congr rfl fun Z _ => ?_
      unfold failProb
      rw [mul_sum]
      refine sum_congr rfl fun g _ => ?_
      have hiff : (∃ st st', ¬ ((Z.1 g st) ∈ (TestSort.mk (te i).2 T Subtype.val b).1 ↔
          (Z.1 g st') ∈ (TestSort.mk (te i).2 T Subtype.val b).1)) ↔
          ∃ s s', ¬ ((te i).2.Realize (Sum.elim ((Z.1 g s).1).1 b) ↔
            (te i).2.Realize (Sum.elim ((Z.1 g s').1).1 b)) := by
        simp only [TestSort.mem_mk]
      by_cases h : ∃ s s', ¬ ((te i).2.Realize (Sum.elim ((Z.1 g s).1).1 b) ↔
          (te i).2.Realize (Sum.elim ((Z.1 g s').1).1 b))
      · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
        ring
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.1 h')]
        ring
    rw [hE]
    refine hf.trans (le_of_eq ?_)
    rw [hεdef]
    ring
  · intro Ω' _ P' hP' hP'1 W hW κ J
    have hW' : ∀ g : G, pmf P' (fun ω => (W ω).1) g = q g := by
      intro g
      have h1 := pmf_law P' W Prod.fst g
      rw [show (Prod.fst ∘ W) = fun ω => (W ω).1 from rfl] at h1
      rw [← h1]
      simp only [hW]
      rw [pmf, Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine (sum_congr rfl fun Z _ => ?_).trans
        (by rw [← mul_sum, hπ1', mul_one] : ∑ Z : Zs, q g * π Z.1 = q g)
      exact (Finset.sum_eq_single g (fun g' _ hne => ite_eq_right hne)
        (fun h => absurd (mem_univ g) h)).trans (ite_eq_left rfl)
    exact info_le (lam := lam) (C := C) hmax hP' hP'1 (fun ω => (W ω).1) hW' J

/-- **A sequence of random pairs with witnesses exists if the bound is false.** -/
theorem exists_stages [Nonempty 𝕄] [Countable L.Symbols]
    (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {p : Set (L.Formula (Fin l))} {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hfail : ∀ p₀ : Finset (L.Formula (Fin l)), (↑p₀ : Set (L.Formula (Fin l))) ⊆ p →
      ∀ C' : ℝ, ∃ (S : Finset (Fin m → 𝕄)) (Tt : Finset (Fin l → 𝕄)), S.Nonempty ∧
      (∀ w ∈ Tt, ∀ ψ ∈ p₀, ψ.Realize w) ∧
      (∀ w ∈ Tt, ∀ w' ∈ Tt, (∀ a ∈ S, φ.Realize (Sum.elim w a) ↔ φ.Realize (Sum.elim w' a)) →
        w = w') ∧ C' * (S.card : ℝ) ^ (1 / ξ) < Tt.card) :
    Nonempty (Stages (𝕄 := 𝕄) p φ ((1 + ξ) / 2) (1 / (1 - ξ))) := by
  classical
  have hξlam : ξ < (1 + ξ) / 2 := by linarith
  have hlam1 : (1 + ξ) / 2 < 1 := by linarith
  have hC : 0 ≤ 1 / (1 - ξ) := by
    have : 0 < 1 - ξ := by linarith
    positivity
  have hlamC : (1 + ξ) / 2 ≤ 1 / (1 - ξ) * (1 - ξ) := by
    have : 1 - ξ ≠ 0 := by linarith
    rw [one_div, inv_mul_cancel₀ this]
    linarith
  obtain ⟨pe, hpe⟩ := exists_surjective_nat (L.Formula (Fin l))
  have : Nonempty (Σ k, L.Formula (Fin l ⊕ Fin k)) := ⟨⟨0, ⊥⟩⟩
  obtain ⟨te, hte⟩ := exists_surjective_nat (Σ k, L.Formula (Fin l ⊕ Fin k))
  have hpj : ∀ j : ℕ, (↑(((range j).image pe).filter fun ψ => ψ ∈ p) :
      Set (L.Formula (Fin l))) ⊆ p := fun j ψ hψ => (mem_filter.1 hψ).2
  choose Ω inst P X Y Z h1 h2 h3 h4 h5 h6 h7 using fun j : ℕ =>
    exists_stageData (φ := φ) hNIP hξ0 hξlam hlam1 hC hlamC
      (((range j).image pe).filter fun ψ => ψ ∈ p) (hfail _ (hpj j)) j te
  exact ⟨{
    Ω := Ω
    fin := inst
    P := P
    nonneg := h1
    sum_one := h2
    X := X
    Y := Y
    Z := Z
    realize_p := fun ψ hψ => by
      obtain ⟨i, rfl⟩ := hpe ψ
      filter_upwards [eventually_gt_atTop i] with j hj ω s
      exact h3 j ω s _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_range.2 hj), hψ⟩)
    realize_X := h4
    realize_Y := h5
    indist := fun k θ ε hε => by
      obtain ⟨i, hi⟩ := hte ⟨k, θ⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (17 / ε)
      filter_upwards [eventually_ge_atTop (max i n)] with j hj
      have key : ∀ x : Σ k, L.Formula (Fin l ⊕ Fin k), x = te i → ∀ b : Fin x.1 → 𝕄,
          cprob (P j) (fun ω => ∃ s s', ¬ (x.2.Realize (Sum.elim (Z j ω s) b) ↔
            x.2.Realize (Sum.elim (Z j ω s') b))) ≤ 17 / ((j : ℝ) + 1) := by
        rintro _ rfl
        exact h6 j i ((le_max_left _ _).trans hj)
      intro b
      refine (key ⟨k, θ⟩ hi.symm b).trans ?_
      have hjn : (n : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn
      nlinarith
    info := fun j Ω' _ P' hP' hP'1 W hW κ J => h7 j Ω' P' hP' hP'1 W hW κ J
    lam_nonneg := by linarith
    lam_lt_one := hlam1
    C_nonneg := hC }⟩

end P0158
