module

public import Formalized.Common.ContinuousLogic.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Saturated structures in continuous logic

A structure `N` is `κ`-saturated if every type over a set of fewer than `κ` parameters, in finitely
many variables, is realized in `N` (`ContinuousLogic.IsSaturated`). Here a complete type over `A` is
described by the values that it gives to the formulas with parameters from `A`; these values have to
be approximated by the values at a tuple from `N`, for finitely many formulas at a time.

The main result is `ContinuousLogic.IsSaturated.exists_tendsto`: if `κ` is infinite and `A` has
fewer than `κ` elements, then the limit of the types over `A` of a family of tuples along an
ultrafilter is realized in `N`. Here the tuples may be infinite, but countable. All uses of the
compactness theorem in the study of generically stable types follow from this statement.
-/

@[expose] public section

open FirstOrder Set Filter Topology Cardinal

universe u v w

namespace ContinuousLogic

variable {L : Language.{u, v}} {N : Type w} [Structure L N]

variable (L) in
/-- Two tuples have the same type over the set `A`. -/
def SameType (A : Set N) {α : Type} (a b : α → N) : Prop :=
  ∀ φ : Formula L (α ⊕ A), φ.realize (Sum.elim a (↑)) = φ.realize (Sum.elim b (↑))

variable (L) in
/-- The structure `N` is `κ`-saturated: complete types in finitely many variables over fewer than
`κ` parameters are realized. The type is given by the values `q φ` of the formulas. -/
def IsSaturated (κ : Cardinal.{w}) (N : Type w) [Structure L N] : Prop :=
  ∀ A : Set N, #A < κ → ∀ (n : ℕ) (q : Formula L (Fin n ⊕ A) → ℝ),
    (∀ (s : Finset (Formula L (Fin n ⊕ A))) (ε : ℝ), 0 < ε →
      ∃ a : Fin n → N, ∀ φ ∈ s, |φ.realize (Sum.elim a (↑)) - q φ| < ε) →
    ∃ a : Fin n → N, ∀ φ, φ.realize (Sum.elim a (↑)) = q φ

/-- A bounded real function converges along every ultrafilter. -/
theorem _root_.Ultrafilter.exists_tendsto_of_abs_le {I : Type*} (V : Ultrafilter I) {f : I → ℝ}
    {C : ℝ} (h : ∀ i, |f i| ≤ C) : ∃ r, Tendsto f V (𝓝 r) := by
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (V.map f)
    (tendsto_principal.2 (Eventually.of_forall fun i => abs_le.1 (h i)))
  exact ⟨r, hr⟩

theorem Formula.exists_tendsto_realize [Nonempty N] {α I : Type*} (V : Ultrafilter I)
    (φ : Formula L α) (a : I → α → N) : ∃ r, Tendsto (fun i => φ.realize (a i)) V (𝓝 r) := by
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := N)
  exact V.exists_tendsto_of_abs_le fun i => hC (a i)

namespace IsSaturated

variable {κ : Cardinal.{w}}

/-- A version of saturation in which the parameters are given by a family. -/
theorem exists_realize (hN : IsSaturated L κ N) {B : Type w} (c : B → N) (hc : #(range c) < κ)
    {n : ℕ} (q : Formula L (Fin n ⊕ B) → ℝ)
    (hq : ∀ (s : Finset (Formula L (Fin n ⊕ B))) (ε : ℝ), 0 < ε →
      ∃ a : Fin n → N, ∀ φ ∈ s, |φ.realize (Sum.elim a c) - q φ| < ε) :
    ∃ a : Fin n → N, ∀ φ, φ.realize (Sum.elim a c) = q φ := by
  classical
  choose t ht using fun x : range c => x.2
  have key : ∀ (a : Fin n → N) (ψ : Formula L (Fin n ⊕ range c)),
      (ψ.relabel (Sum.map id t)).realize (Sum.elim a c) = ψ.realize (Sum.elim a (↑)) := by
    intro a ψ
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    exact congrArg _ (congrArg _ (funext ht))
  obtain ⟨a, ha⟩ := hN (range c) hc n (fun ψ => q (ψ.relabel (Sum.map id t))) fun s ε hε => by
    obtain ⟨a, ha⟩ := hq (s.image fun ψ => ψ.relabel (Sum.map id t)) ε hε
    exact ⟨a, fun ψ hψ => by
      have := ha _ (Finset.mem_image_of_mem _ hψ)
      rwa [key] at this⟩
  refine ⟨a, fun φ => ?_⟩
  let ψ : Formula L (Fin n ⊕ range c) := φ.relabel (Sum.map id (rangeFactorization c))
  have h1 : ∀ a : Fin n → N, ψ.realize (Sum.elim a (↑)) = φ.realize (Sum.elim a c) := by
    intro a
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  rw [← h1, ha]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨b, hb⟩ := hq {φ, ψ.relabel (Sum.map id t)} (ε / 2) (half_pos hε)
  have h2 := hb φ (by simp)
  have h3 := hb (ψ.relabel (Sum.map id t)) (by simp)
  rw [key, h1] at h3
  rw [Real.dist_eq, abs_le]
  rw [abs_lt] at h2 h3
  constructor <;> linarith

variable [Nonempty N] {A : Set N} {I : Type*} (V : Ultrafilter I) (v : I → ℕ → N)

/-- One step in the construction of a sequence that realizes the limit of the types of the
sequences `v i`. -/
theorem exists_step (hN : IsSaturated L κ N) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {n : ℕ} {a : ℕ → N}
    (ha : ∀ φ : Formula L (Fin n ⊕ A),
      Tendsto (fun i => φ.realize (Sum.elim (fun k : Fin n => v i k) (↑))) V
        (𝓝 (φ.realize (Sum.elim (fun k : Fin n => a k) (↑))))) :
    ∃ b : N, ∀ φ : Formula L (Fin (n + 1) ⊕ A),
      Tendsto (fun i => φ.realize (Sum.elim (fun k : Fin (n + 1) => v i k) (↑))) V
        (𝓝 (φ.realize (Sum.elim (fun k : Fin (n + 1) => Function.update a n b k) (↑)))) := by
  classical
  let c : (ℕ → N) → Fin n ⊕ A → N := fun a => Sum.elim (fun k : Fin n => a k) (↑)
  choose q hq using fun ψ : Formula L (Fin 1 ⊕ (Fin n ⊕ A)) =>
    ψ.exists_tendsto_realize V fun i => Sum.elim (fun _ => v i n) (c (v i))
  have hc : #(range (c a)) < κ := by
    refine mk_range_le.trans_lt ?_
    rw [mk_sum, mk_fin, lift_natCast, lift_uzero]
    exact add_lt_of_lt hκ ((natCast_lt_aleph0).trans_le hκ) hA
  obtain ⟨b, hb⟩ := hN.exists_realize (c a) hc q fun s ε hε => by
    -- the infimum of the distances to the prescribed values is a formula in the first `n` variables
    let ψ : Formula L ((Fin n ⊕ A) ⊕ Fin 1) :=
      Formula.sum fun φ : Fin s.card =>
        ((s.equivFin.symm φ : Formula L (Fin 1 ⊕ (Fin n ⊕ A))).relabel Sum.swap -
          Formula.const (q (s.equivFin.symm φ))).abs
    have hψ : ∀ (d : Fin n ⊕ A → N) (b : Fin 1 → N), ψ.realize (Sum.elim d b) =
        ∑ φ : s, |φ.1.realize (Sum.elim b d) - q φ| := by
      intro d b
      simp only [ψ, Formula.realize_sum, Formula.realize_abs, Formula.realize_sub,
        Formula.realize_relabel, Sum.elim_swap, Formula.realize_const]
      exact s.equivFin.symm.sum_comp fun φ : s => |φ.1.realize (Sum.elim b d) - q φ|
    have h0 : Tendsto (fun i => ψ.realize (Sum.elim (c (v i)) fun _ => v i n)) V (𝓝 0) := by
      simp only [hψ]
      rw [show (0 : ℝ) = ∑ φ : s, |q φ - q φ| by simp]
      exact tendsto_finsetSum _ fun φ _ => ((hq φ.1).sub_const _).abs
    have h1 : (Formula.inf ψ).realize (c a) < ε :=
      (le_of_tendsto_of_tendsto' (ha (Formula.inf ψ)) h0 fun i =>
        Formula.realize_inf_le ψ _ _).trans_lt hε
    obtain ⟨b, hb⟩ := Formula.exists_realize_lt_of_inf h1
    refine ⟨b, fun φ hφ => lt_of_le_of_lt ?_ hb⟩
    rw [hψ]
    exact Finset.single_le_sum (f := fun φ : s => |φ.1.realize (Sum.elim b (c a)) - q φ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨φ, hφ⟩)
  refine ⟨b 0, fun φ => ?_⟩
  let g : Fin (n + 1) ⊕ A → Fin 1 ⊕ (Fin n ⊕ A) :=
    Sum.elim (Fin.lastCases (.inl 0) fun k => .inr (.inl k)) fun x => .inr (.inr x)
  have hg : ∀ (d : ℕ → N) (e : N), Sum.elim (fun _ => e) (c d) ∘ g =
      Sum.elim (fun k : Fin (n + 1) => Function.update d n e k) (↑) := by
    intro d e
    funext x
    rcases x with k | x
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [g]
      · simp [g, c, k.2.ne]
    · simp [g, c]
  have h1 := hq (φ.relabel g)
  rw [← hb] at h1
  simp only [Formula.realize_relabel, hg, Function.update_eq_self] at h1
  convert h1 using 3
  rw [← hg]
  congr
  funext k
  rw [Subsingleton.elim k 0]

/-- The limit of the types of a family of countable tuples along an ultrafilter is realized. -/
theorem exists_tendsto (hN : IsSaturated L κ N) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {ζ : Type}
    [Countable ζ] (v : I → ζ → N) :
    ∃ a : ζ → N, ∀ φ : Formula L (ζ ⊕ A), Tendsto (fun i => φ.realize (Sum.elim (v i) (↑))) V
      (𝓝 (φ.realize (Sum.elim a (↑)))) := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ζ
  let x₀ : N := Classical.arbitrary N
  let v' : I → ℕ → N := fun i => Function.extend f (v i) fun _ => x₀
  -- the sequence is constructed step by step
  let P : ℕ → (ℕ → N) → Prop := fun n a => ∀ φ : Formula L (Fin n ⊕ A),
    Tendsto (fun i => φ.realize (Sum.elim (fun k : Fin n => v' i k) (↑))) V
      (𝓝 (φ.realize (Sum.elim (fun k : Fin n => a k) (↑))))
  have h0 : P 0 fun _ => x₀ := fun φ => by
    refine tendsto_const_nhds.congr fun i => ?_
    exact congrArg _ (congrArg (Sum.elim · _) (Subsingleton.elim _ _))
  have hs : ∀ n (a : {a // P n a}), ∃ b : N, P (n + 1) (Function.update a.1 n b) :=
    fun n a => hN.exists_step V v' hκ hA a.2
  choose b hb using hs
  let F : ∀ n, {a // P n a} := fun n =>
    Nat.rec ⟨fun _ => x₀, h0⟩ (fun n a => ⟨Function.update a.1 n (b n a), hb n a⟩) n
  let a : ℕ → N := fun k => (F (k + 1)).1 k
  have hF : ∀ n, ∀ k < n, (F n).1 k = a k := by
    intro n
    induction n with
    | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact (Function.update_of_ne hk.ne _ _).trans (ih k hk)
      · rfl
  have ha : ∀ n, P n a := fun n φ => by
    have := (F n).2 φ
    rwa [show (fun k : Fin n => (F n).1 k) = fun k : Fin n => a k from
      funext fun k => hF n k k.2] at this
  refine ⟨a ∘ f, fun φ => ?_⟩
  -- a formula contains only finitely many variables
  obtain ⟨β, hβ, φ', g, rfl⟩ := φ.exists_finite_relabel
  obtain ⟨n, hn⟩ : ∃ n, ∀ x : β, ∀ z, g x = .inl z → f z < n := by
    obtain ⟨n, hn⟩ := (finite_range fun x : β => Sum.elim f (fun _ => 0) (g x)).bddAbove
    exact ⟨n + 1, fun x z hz => Nat.lt_succ_of_le (hn ⟨x, by simp [hz]⟩)⟩
  let g' : β → Fin n ⊕ A := fun x => match h : g x with
    | .inl z => .inl ⟨f z, hn x z h⟩
    | .inr y => .inr y
  have hg' : ∀ d : ℕ → N, Sum.elim (fun k : Fin n => d k) (↑) ∘ g' = Sum.elim (d ∘ f) (↑) ∘ g := by
    intro d
    funext x
    simp only [g', Function.comp_apply]
    split <;> rename_i h <;> simp [h]
  have := ha n (φ'.relabel g')
  simp only [Formula.realize_relabel, hg'] at this ⊢
  convert this using 5 with i
  exact funext fun z => (hf.extend_apply (v i) (fun _ => x₀) z).symm

end IsSaturated

end ContinuousLogic
