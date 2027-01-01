module

public import Formalized.Common.ContinuousLogic.GenericallyStable

/-!
# Types over an elementary extension, seen from the small structure

Let `j : K → N` be an elementary map between structures of continuous logic, and let `p` be a global
type over `N`.

* The values of `p` at the formulas with parameters from `K` are limits of values at tuples from `K`
  along one ultrafilter (`ContinuousLogic.GlobalType.exists_ultrafilter`).
* If `p` is generically stable over a small subset of `K`, then for finitely many formulas `Φ t` the
  values `Φ t (x, z)` at `p` are approximated, uniformly in `z`, by averages over finitely many
  tuples from `K`. Moreover, one finite family of tuples suffices, and it is enough to take the
  averages over large sets of indices, which are chosen in advance
  (`ContinuousLogic.GlobalType.IsGenericallyStable.exists_samples`).
-/

public section

open FirstOrder Set Filter Topology Cardinal

universe u v w w'

namespace ContinuousLogic

variable {L : Language.{u, v}} {N : Type w} [Structure L N] [Nonempty N] {K : Type w'}
  [Structure L K] [Nonempty K] {x : Type} [Finite x] {j : K → N}

/-- The restriction of a global type to an elementary substructure `K` is a limit of types of tuples
from `K`. -/
theorem GlobalType.exists_ultrafilter (p : GlobalType L N x) (hj : IsElementary L j) :
    ∃ V : Ultrafilter (x → K), ∀ {ζ : Type} (Φ : Formula L (x ⊕ ζ)) (z : ζ → K),
      Tendsto (fun g => Φ.realize (Sum.elim g z)) V (𝓝 (p.eval Φ (j ∘ z))) := by
  classical
  have h : ∀ i : Finset (Formula L (x ⊕ K)) × ℕ, ∃ g : x → K, ∀ φ ∈ i.1,
      |φ.realize (Sum.elim g id) - p.eval φ j| < 1 / ((i.2 : ℝ) + 1) := by
    intro i
    have hi : (0 : ℝ) < 1 / ((i.2 : ℝ) + 1) := by positivity
    obtain ⟨a, ha⟩ := p.exists_approx (ι := i.1) (fun φ => φ.1) (fun _ => j) (half_pos hi)
    obtain ⟨g, hg⟩ := hj.exists_approx (ι := Fin i.1.card)
      (fun k => (i.1.equivFin.symm k).1) a (half_pos hi)
    refine ⟨g, fun φ hφ => ?_⟩
    have h1 := hg (i.1.equivFin ⟨φ, hφ⟩)
    have h2 := ha ⟨φ, hφ⟩
    rw [Equiv.symm_apply_apply] at h1
    have := abs_sub_le (φ.realize (Sum.elim g id)) (φ.realize (Sum.elim a j)) (p.eval φ j)
    linarith
  choose g hg using h
  let W : Ultrafilter (Finset (Formula L (x ⊕ K)) × ℕ) := Ultrafilter.of atTop
  have hW : (W : Filter (Finset (Formula L (x ⊕ K)) × ℕ)) ≤ atTop := Ultrafilter.of_le _
  refine ⟨W.map g, fun {ζ} Φ z => ?_⟩
  rw [Ultrafilter.coe_map, tendsto_map'_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_snd.comp prod_atTop_atTop_eq.ge).mono_left hW))
  filter_upwards [hW (Ici_mem_atTop
    (({Φ.relabel (Sum.map id z)}, 0) : Finset (Formula L (x ⊕ K)) × ℕ))] with i hi
  have := hg i (Φ.relabel (Sum.map id z)) (hi.1 (by simp))
  rw [Formula.realize_relabel, Sum.elim_comp_map, GlobalType.eval_relabel] at this
  exact this.le

namespace GlobalType

variable {κ : Cardinal.{w}} {p : GlobalType L N x} {A : Set N}

variable (p A) in
/-- The number `n₀` is a sufficient sample size for the formula `Φ` and the error `ε`: the average
over at least `n₀` terms of a Morley sequence in `p` over `A` approximates `p` up to `ε`. -/
@[expose] def IsSampleSize {ζ : Type} (Φ : Formula L (x ⊕ ζ)) (ε : ℝ) (n₀ : ℕ) : Prop :=
  0 < n₀ ∧ ∀ a, p.IsMorley A a → ∀ I : Finset ℕ, n₀ ≤ I.card → ∀ c : ζ → N,
    |∑ i ∈ I, Φ.realize (Sum.elim (a i) c) - I.card * p.eval Φ c| ≤ I.card * ε

/-- The difference between a sum of values of `Φ` and a multiple of the value of `D`, as a formula.
The variables of the samples have names in `α × x`, and the parameters of `D` have names in `J`. -/
@[expose] noncomputable def errorFormula {α ζ : Type} {B : Type*} {J : Type w'} (I : Finset α)
    (Φ : Formula L (x ⊕ ζ)) (D : Formula L (ζ ⊕ B)) (s : B → J) :
    Formula L (((α × x) ⊕ J) ⊕ ζ) :=
  (Formula.sum (fun i : I => Φ.relabel (Sum.elim (fun k => Sum.inl (Sum.inl (i.1, k))) Sum.inr)) -
    Formula.const (I.card : ℝ) *
      D.relabel (Sum.elim Sum.inr fun y => Sum.inl (Sum.inr (s y)))).abs

omit [Finite x] in
theorem realize_errorFormula {α ζ : Type} {B : Type*} {J : Type w'} (I : Finset α)
    (Φ : Formula L (x ⊕ ζ)) (D : Formula L (ζ ⊕ B)) (s : B → J) {M : Type*} [Structure L M]
    (b : α → x → M) (c : J → M) (z : ζ → M) :
    (errorFormula I Φ D s).realize (Sum.elim (Sum.elim (fun y : α × x => b y.1 y.2) c) z) =
      |∑ i ∈ I, Φ.realize (Sum.elim (b i) z) - I.card * D.realize (Sum.elim z (c ∘ s))| := by
  simp only [errorFormula, Formula.realize_abs, Formula.realize_sub, Formula.realize_sum,
    Formula.realize_mul, Formula.realize_const, Formula.realize_relabel, Sum.comp_elim]
  rw [← Finset.sum_coe_sort I]
  rfl

/-- Averages over finitely many tuples from an elementary substructure `K` approximate a generically
stable type over a subset of `K`, for finitely many formulas and sets of indices at the same
time. -/
theorem IsGenericallyStable.exists_samples (hp : p.IsGenericallyStable A) (hN : IsSaturated L κ N)
    (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hj : IsElementary L j) (hAj : A ⊆ range j) {α T : Type} [Finite α]
    [Finite T] {ζ : T → Type} [∀ t, Finite (ζ t)] (Φ : ∀ t, Formula L (x ⊕ ζ t))
    (I : T → Finset α) {ε : T → ℝ} (hε : ∀ t, 0 < ε t)
    (hI : ∀ t, p.IsSampleSize A (Φ t) (ε t / 4) (I t).card) :
    ∃ f : α → x → K, ∀ (t : T) (z : ζ t → K),
      |∑ i ∈ I t, (Φ t).realize (Sum.elim (f i) z) - (I t).card * p.eval (Φ t) (j ∘ z)| ≤
        (I t).card * ε t := by
  classical
  obtain ⟨a, ha⟩ := p.exists_isMorley hN hκ hA
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  choose D hD using fun t => hp.exists_definition hN hκ hA (Φ t) (ε := ε t / 4)
    (by linarith [hε t])
  choose s hs using fun y : A => hAj y.2
  -- the errors are given by formulas with parameters from `K`
  let Ψ : ∀ t, Formula L (((α × x) ⊕ K) ⊕ ζ t) := fun t => errorFormula (I t) (Φ t) (D t) s
  have hcard : ∀ t, (0 : ℝ) < (I t).card := fun t => Nat.cast_pos.2 (hI t).1
  -- at a Morley sequence it is small
  have h1 : ∀ t, (Formula.sup (Ψ t)).realize (Sum.elim (fun y : α × x => a (e y.1) y.2) j) ≤
      (I t).card * (ε t / 2) := by
    intro t
    refine Formula.realize_sup_le fun z => ?_
    rw [realize_errorFormula (I t) (Φ t) (D t) s (fun i => a (e i)) j z,
      show j ∘ s = Subtype.val from funext hs]
    have h2 := (hI t).2 a ha ((I t).map ⟨e, he⟩) (by simp) z
    simp only [Finset.sum_map, Finset.card_map, Function.Embedding.coeFn_mk] at h2
    have h3 : |(I t).card * p.eval (Φ t) z - (I t).card * (D t).realize (Sum.elim z (↑))| ≤
        (I t).card * (ε t / 4) := by
      rw [← mul_sub, abs_mul, abs_of_pos (hcard t)]
      exact mul_le_mul_of_nonneg_left (hD t z) (hcard t).le
    refine (abs_sub_le _ _ _).trans ((add_le_add h2 h3).trans (le_of_eq (by ring)))
  -- so it is small at a tuple from `K`
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t, δ ≤ (I t).card * (ε t / 4) := by
    rcases isEmpty_or_nonempty T with hT | hT
    · exact ⟨1, one_pos, fun t => hT.elim t⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min fun t => (I t).card * (ε t / 4)
      exact ⟨_, mul_pos (hcard t₀) (by linarith [hε t₀]), ht₀⟩
  obtain ⟨f, hf⟩ := hj.exists_approx (fun t => Formula.sup (Ψ t))
    (fun y : α × x => a (e y.1) y.2) hδ
  refine ⟨fun i k => f (i, k), fun t z => ?_⟩
  have h2 := (realize_errorFormula (I t) (Φ t) (D t) s (fun i k => f (i, k)) id z).symm.trans_le
    ((Formula.le_realize_sup (Ψ t) (Sum.elim f id) z).trans
      ((sub_lt_iff_lt_add.1 ((le_abs_self _).trans_lt (hf t))).le.trans
        (add_le_add (hδt t) (h1 t))))
  have h3 := hD t (j ∘ z)
  have h4 : (D t).realize (Sum.elim (j ∘ z) (↑)) = (D t).realize (Sum.elim z s) := by
    rw [← hj.realize, Sum.comp_elim, show j ∘ s = Subtype.val from funext hs]
  rw [h4, abs_sub_comm] at h3
  have h5 : |(I t).card * (D t).realize (Sum.elim z s) - (I t).card * p.eval (Φ t) (j ∘ z)| ≤
      (I t).card * (ε t / 4) := by
    rw [← mul_sub, abs_mul, abs_of_pos (hcard t)]
    exact mul_le_mul_of_nonneg_left h3 (hcard t).le
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h5).trans (le_of_eq (by ring)))

end GlobalType

end ContinuousLogic
