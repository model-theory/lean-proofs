module

public import Formalized.P0160.Limit

/-!
# The exchange of two positions for the differences `x - β`

Let `x`, `c_i`, `d_i` and `β_j` be elements with support in `{0}`, and let `σ` and `τ` be shifts
that move `0` to the right and to the left. Suppose that neither `x` nor any of the different `β_j`
has a support outside of the interval `[τ(0), σ(0)]`. Then the integral of a continuous homogeneous
function of the numbers `log |c_i|`, `log |σ(d_i)|` and `log |x - σ(β_j)|` does not change if `σ` is
replaced by `τ`.

## Main results

* `P0160.System.shift_notMem_outer` and `P0160.System.ne_of_notMem_outer`: the hypotheses on `β_j`
  and `x` are preserved by the shifts.
* `P0160.System.integral_exchange`: the statement above.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw Function Filter Topology

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {σ τ : ℚ ↪o ℚ}

theorem shift_mem_supp_singleton (σ : ℚ ↪o ℚ) {c : S.L} (hc : c ∈ S.supp {0}) :
    S.shift σ c ∈ S.supp {σ 0} := by
  simpa using S.shift_mem_supp σ hc

/-- If `β` has support in `{0}`, but no support outside of the interval `[a, b]`, then its image
under a shift that moves `0` to a point of the interval has no support outside of the interval
either. -/
theorem shift_notMem_outer {a b : ℚ} (h0 : a ≤ 0 ∧ 0 ≤ b) (hσ : a ≤ σ 0 ∧ σ 0 ≤ b) {β : S.L}
    (hβ : β ∈ S.supp {0}) (hβo : β ∉ S.outer a b) : S.shift σ β ∉ S.outer a b := by
  rintro ⟨F, hF, h⟩
  obtain ⟨π, hπF, hπ⟩ := exists_shift_one hF hσ h0
  have h1 : S.shift π (S.shift σ β) = S.shift σ β := shift_eq_self h hπF
  have h2 : S.shift π (S.shift σ β) = β := by
    rw [S.shift_shift]
    exact shift_eq_self hβ (by simpa using hπ)
  exact hβo ⟨F, hF, by rwa [← h2, h1]⟩

/-- An element `x` with support in `{0}` that has no support outside of the interval `[a, b]` is
different from every element with support in `{s}`, if `s` is an end of the interval. -/
theorem ne_of_notMem_outer {a b s : ℚ} (ha : a < 0) (hb : 0 < b) (hs : s = a ∨ s = b) {x β : S.L}
    (hx : x ∈ S.supp {0}) (hxo : x ∉ S.outer a b) (hβ : β ∈ S.supp {s}) : x ≠ β := by
  rintro rfl
  obtain ⟨π, hπ0, hπ⟩ : ∃ π : ℚ ↪o ℚ, π 0 = 0 ∧ (π s < a ∨ b < π s) := by
    rcases hs with rfl | rfl
    · obtain ⟨π, h1, h2⟩ := exists_shift_one (F := {0}) (a := s - 1) (b := s) (i := s) (j := s - 1)
        (by simpa using .inr ha) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
      exact ⟨π, h1 0 (by simp), .inl (by linarith)⟩
    · obtain ⟨π, h1, h2⟩ := exists_shift_one (F := {0}) (a := s) (b := s + 1) (i := s) (j := s + 1)
        (by simpa using .inl hb) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      exact ⟨π, h1 0 (by simp), .inr (by linarith)⟩
  refine hxo ⟨_, ?_, by
    rw [← shift_eq_self hx (σ := π) (by simpa using hπ0)]
    exact S.shift_mem_supp π hβ⟩
  simpa [IsOuter] using hπ

section Approximants

variable {ι₀ ι₁ J : Type*}

/-- The minimum of the upper bounds as a homogeneous function of logarithms. The variables stand for
the logarithms of `|c_i|`, of `|x - κ_i|`, of `|2|`, of `|d_i|` and of `|κ_i - β_j|`. -/
noncomputable def minForm (N : ℕ → ℕ) (n : ℕ) (j : J)
    (v : (ι₀ ⊕ Fin (n + 1) ⊕ Unit) ⊕ (ι₁ ⊕ J × Fin (n + 1)) → ℝ) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun i =>
    max (v (.inl (.inr (.inl (Fin.ofNat (n + 1) i)))) +
        (N i + 1) * max (v (.inl (.inr (.inr ())))) 0)
      (v (.inr (.inr (j, Fin.ofNat (n + 1) i))) +
        (N i + 1 : ℝ)⁻¹ * max (v (.inl (.inr (.inr ())))) 0)

theorem isHomogeneous_minForm (N : ℕ → ℕ) (n : ℕ) (j : J) :
    IsHomogeneous (minForm (ι₀ := ι₀) (ι₁ := ι₁) N n j) :=
  .finsetInf' _ fun _ _ => .sup
    ((isHomogeneous_apply _).add (((isHomogeneous_apply _).sup isHomogeneous_zero).const_mul _))
    ((isHomogeneous_apply _).add (((isHomogeneous_apply _).sup isHomogeneous_zero).const_mul _))

theorem continuous_minForm (N : ℕ → ℕ) (n : ℕ) (j : J) :
    Continuous (minForm (ι₀ := ι₀) (ι₁ := ι₁) N n j) := by
  refine Continuous.finset_inf'_apply _ fun _ _ => ?_
  fun_prop

variable [Fintype J] [DecidableEq J]

/-- The approximant as a homogeneous function of logarithms. -/
noncomputable def approxForm (Φ : ((ι₀ ⊕ ι₁) ⊕ J → ℝ) → ℝ) (N : ℕ → ℕ) (n : ℕ)
    (v : (ι₀ ⊕ Fin (n + 1) ⊕ Unit) ⊕ (ι₁ ⊕ J × Fin (n + 1)) → ℝ) : ℝ :=
  Φ (Sum.elim (Sum.elim (fun i => v (.inl (.inl i))) fun i => v (.inr (.inl i)))
      fun j => minForm N n j v) + ∑ j, negBasis Φ j * minForm N n j v

theorem isHomogeneous_approxForm {Φ : ((ι₀ ⊕ ι₁) ⊕ J → ℝ) → ℝ} (hΦ : IsHomogeneous Φ)
    (N : ℕ → ℕ) (n : ℕ) : IsHomogeneous (approxForm Φ N n) := by
  refine IsHomogeneous.add ?_ (.finsetSum fun j _ => (isHomogeneous_minForm N n j).const_mul _)
  refine hΦ.comp (f := fun k v => Sum.elim (Sum.elim (fun i => v (.inl (.inl i)))
    fun i => v (.inr (.inl i))) (fun j => minForm N n j v) k) fun k => ?_
  rcases k with (k | k) | k
  exacts [isHomogeneous_apply _, isHomogeneous_apply _, isHomogeneous_minForm N n k]

theorem continuous_approxForm {Φ : ((ι₀ ⊕ ι₁) ⊕ J → ℝ) → ℝ} (hΦ : Continuous Φ) (N : ℕ → ℕ)
    (n : ℕ) : Continuous (approxForm Φ N n) := by
  refine (hΦ.comp (continuous_pi fun k => ?_)).add
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_minForm N n j))
  rcases k with (k | k) | k
  exacts [continuous_apply _, continuous_apply _, continuous_minForm N n k]

end Approximants

section Main

variable [Countable S.L] {ι₀ ι₁ J : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype J] [DecidableEq J]
  {x : S.L} {c : ι₀ → S.L} {d : ι₁ → S.L} {β : J → S.L} {q : ℕ → S.L × ℕ}
  {Φ : ((ι₀ ⊕ ι₁) ⊕ J → ℝ) → ℝ}

/-- The tuple of the `c_i`, of the differences `x - κ_i` for `i ≤ n`, and of the number `2`. -/
def fixedTuple (x : S.L) (c : ι₀ → S.L) (q : ℕ → S.L × ℕ) (n : ℕ) :
    ι₀ ⊕ Fin (n + 1) ⊕ Unit → S.L :=
  Sum.elim c (Sum.elim (fun i => x - (q i).1) fun _ => 2)

/-- The tuple of the `d_i` and of the differences `κ_i - β_j` for `i ≤ n`. -/
def movingTuple (d : ι₁ → S.L) (β : J → S.L) (q : ℕ → S.L × ℕ) (n : ℕ) :
    ι₁ ⊕ J × Fin (n + 1) → S.L :=
  Sum.elim d fun p => (q p.2).1 - β p.1

omit [Countable S.L] [Fintype ι₀] [Fintype ι₁] in
/-- The approximant is a homogeneous function of the logarithms of the absolute values of a tuple
that does not move and of the image of a second tuple under a shift `ρ`. The shift has to fix the
supports of the elements `κ_i`. -/
theorem approximant_eq (R : S.H.Repr) {ρ ρ' : ℚ ↪o ℚ} (hρ : ρ' 0 = ρ 0)
    (hd : ∀ i, d i ∈ S.supp {0}) (hβ : ∀ j, β j ∈ S.supp {0}) {n : ℕ}
    (hq : ∀ i ≤ n, S.shift ρ' (q i).1 = (q i).1) (w : R.Ω) :
    approximant R x (Sum.elim c fun i => S.shift ρ (d i)) (fun j => S.shift ρ (β j)) q Φ n w =
      approxForm Φ (fun i => (q i).2) n fun i => lg R w
        (Sum.elim (fixedTuple x c q n) (fun k => S.shift ρ' (movingTuple d β q n k)) i) := by
  have h1 {z : S.L} (hz : z ∈ S.supp {0}) : S.shift ρ' z = S.shift ρ z :=
    S.shift_congr hz (by simpa using hρ)
  have h2 (j : J) : infUpper R x (S.shift ρ (β j)) q n w =
      minForm (fun i => (q i).2) n j fun i => lg R w
        (Sum.elim (fixedTuple x c q n) (fun k => S.shift ρ' (movingTuple d β q n k)) i) := by
    refine Finset.inf'_congr _ rfl fun i hi => ?_
    have h3 : ((Fin.ofNat (n + 1) i : Fin (n + 1)) : ℕ) = i :=
      Nat.mod_eq_of_lt (Finset.mem_range.1 hi)
    simp only [fixedTuple, movingTuple, Sum.elim_inl, Sum.elim_inr, h3, map_sub, h1 (hβ j),
      hq i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), upper, two, div_eq_inv_mul]
  simp only [approximant, approxForm, h2]
  congr 2
  funext k
  rcases k with (k | k) | k
  · rfl
  · simp only [movingTuple, Sum.elim_inl, Sum.elim_inr, h1 (hd k)]
  · rfl

/-- **The exchange of two positions.** Let `x`, `c_i`, `d_i` and `β_j` have support in `{0}`, and
let `σ` and `τ` be shifts with `τ(0) < 0 < σ(0)`. Suppose that `x` and the different elements `β_j`
have no support outside of the interval `[τ(0), σ(0)]`. Then the integral of a continuous
homogeneous function of the numbers `log |c_i|`, `log |σ(d_i)|` and `log |x - σ(β_j)|` does not
change if `σ` is replaced by `τ`. -/
theorem integral_exchange (hS : S.IsClosed) (R : S.H.Repr) (hσ : 0 < σ 0) (hτ : τ 0 < 0)
    (hx : x ∈ S.supp {0}) (hxo : x ∉ S.outer (τ 0) (σ 0)) (hc : ∀ i, c i ∈ S.supp {0})
    (hd : ∀ i, d i ∈ S.supp {0}) (hβ : ∀ j, β j ∈ S.supp {0})
    (hβo : ∀ j, β j ∉ S.outer (τ 0) (σ 0)) (hinj : Injective β) (hΦ : Continuous Φ)
    (hhom : IsHomogeneous Φ) :
    ∫ w, Φ (Sum.elim (fun i => lg R w (Sum.elim c (fun i => S.shift σ (d i)) i))
        fun j => lg R w (x - S.shift σ (β j))) ∂R.ν =
      ∫ w, Φ (Sum.elim (fun i => lg R w (Sum.elim c (fun i => S.shift τ (d i)) i))
        fun j => lg R w (x - S.shift τ (β j))) ∂R.ν := by
  have h0 : τ 0 ≤ 0 ∧ 0 ≤ σ 0 := ⟨hτ.le, hσ.le⟩
  -- an enumeration of the pairs `(κ, N)`
  obtain ⟨q, hq, hqs⟩ : ∃ q : ℕ → S.L × ℕ, (∀ n, (q n).1 ∈ S.outer (τ 0) (σ 0)) ∧
      ∀ κ ∈ S.outer (τ 0) (σ 0), ∀ N, ∃ n, q n = (κ, N) := by
    have : Nonempty (S.outer (τ 0) (σ 0)) := ⟨⟨0, zero_mem_outer _ _⟩⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (S.outer (τ 0) (σ 0) × ℕ)
    refine ⟨fun n => ((f n).1, (f n).2), fun n => (f n).1.2, fun κ hκ N => ?_⟩
    obtain ⟨n, hn⟩ := hf (⟨κ, hκ⟩, N)
    exact ⟨n, congrArg (fun p => ((p.1 : S.L), p.2)) hn⟩
  -- the two limits
  have hdata (ρ : ℚ ↪o ℚ) (hρ : ρ 0 = τ 0 ∨ ρ 0 = σ 0) : Data S (τ 0) (σ 0) (ρ 0) x
      (Sum.elim c fun i => S.shift ρ (d i)) fun j => S.shift ρ (β j) :=
    { ha := hτ
      hb := hσ
      hs := hρ
      hx := hx
      hxo := hxo
      hy := fun i => by
        rcases i with i | i
        exacts [.inl (hc i), .inr (shift_mem_supp_singleton ρ (hd i))]
      hβ := fun j => shift_mem_supp_singleton ρ (hβ j)
      hβo := fun j => shift_notMem_outer h0 (by
        rcases hρ with h | h <;> rw [h]
        exacts [⟨le_rfl, h0.1.trans h0.2⟩, ⟨h0.1.trans h0.2, le_rfl⟩]) (hβ j) (hβo j)
      injective := fun j j' h => hinj ((S.shift ρ).injective h)
      hxβ := fun j => ne_of_notMem_outer hτ hσ hρ hx hxo (shift_mem_supp_singleton ρ (hβ j)) }
  have h1 := (hdata σ (.inr rfl)).tendsto_integral hS R hq hqs hΦ hhom
  have h2 := (hdata τ (.inl rfl)).tendsto_integral hS R hq hqs hΦ hhom
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  -- the integrals of the approximants agree, because of the symmetry
  choose G hG hGq using hq
  let F := (Finset.range (n + 1)).biUnion G
  have hF : IsOuter (τ 0) (σ 0) F := fun f hf => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hf
    exact hG i f hi
  have hqF {i : ℕ} (hi : i ≤ n) : (q i).1 ∈ S.supp F :=
    mem_supp_of_subset (Finset.subset_biUnion_of_mem G (Finset.mem_range.2 (by lia))) (hGq i)
  obtain ⟨σ', hσF, hσ'⟩ := exists_shift_one hF h0 ⟨h0.1.trans h0.2, le_rfl⟩
  obtain ⟨τ', hτF, hτ'⟩ := exists_shift_one hF h0 ⟨le_rfl, h0.1.trans h0.2⟩
  have h3 := integral_symm R (F := F) hσF hτF (by rwa [hσ']) (by rwa [hτ'])
    (c := fixedTuple x c q n) (fun i => ?_) (d := movingTuple d β q n) (fun k => ?_)
    (continuous_approxForm hΦ (fun i => (q i).2) n).measurable
    (isHomogeneous_approxForm hhom (fun i => (q i).2) n) fun ρ =>
      (isHomogeneous_approxForm hhom (fun i => (q i).2) n).integrable_comp
        (continuous_approxForm hΦ (fun i => (q i).2) n) fun i => integrable_lg R _
  · refine Eq.trans ?_ (h3.symm.trans ?_)
    · exact integral_congr_ae (.of_forall fun w => approximant_eq R hτ' hd hβ
        (fun i hi => shift_eq_self (hqF hi) hτF) w)
    · exact integral_congr_ae (.of_forall fun w => (approximant_eq R hσ' hd hβ
        (fun i hi => shift_eq_self (hqF hi) hσF) w).symm)
  · rcases i with i | i | i
    · exact mem_supp_of_subset (by simp) (hc i)
    · exact sub_mem (mem_supp_of_subset (by simp) hx)
        (mem_supp_of_subset (Finset.subset_insert _ _) (hqF (Nat.lt_succ_iff.1 i.2)))
    · exact ofNat_mem _ 2
  · rcases k with k | k
    · exact mem_supp_of_subset (by simp) (hd k)
    · exact sub_mem (mem_supp_of_subset (Finset.subset_insert _ _) (hqF (Nat.lt_succ_iff.1 k.2.2)))
        (mem_supp_of_subset (by simp) (hβ k.1))

end Main

end P0160.System
